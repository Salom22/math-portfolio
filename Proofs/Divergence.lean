import Mathlib.MeasureTheory.Integral.DivergenceTheorem

open MeasureTheory Set
open scoped Interval
namespace Portfolio

-- The two columns of the derivative give the normal rates of change.
theorem rectangle_flux (P Q : ℝ × ℝ → ℝ)
    (DP DQ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ)
    (a b c d : ℝ)
    (hp : ∀ z, HasFDerivAt P (DP z) z)
    (hq : ∀ z, HasFDerivAt Q (DQ z) z)
    (hc : Continuous (fun z => DP z (1,0) + DQ z (0,1))) :
    (∫ x in a..b, ∫ y in c..d, DP (x,y) (1,0) + DQ (x,y) (0,1)) =
      ((∫ x in a..b, Q (x,d)) - (∫ x in a..b, Q (x,c))) +
      ((∫ y in c..d, P (b,y)) - (∫ y in c..d, P (a,y))) := by
  have cp : Continuous P := continuous_iff_continuousAt.mpr
    (fun z => (hp z).continuousAt)
  have cq : Continuous Q := continuous_iff_continuousAt.mpr
    (fun z => (hq z).continuousAt)
  have compact := (isCompact_uIcc (a := a) (b := b)).prod
    (isCompact_uIcc (a := c) (b := d))

  rw [← add_sub_assoc]
  exact integral2_divergence_prod_of_hasFDerivAt_off_countable
    P Q DP DQ a c b d ∅ countable_empty cp.continuousOn cq.continuousOn
    (fun z _ => hp z) (fun z _ => hq z)
    (hc.continuousOn.integrableOn_compact compact)

end Portfolio

namespace Portfolio

-- F(x,y) = (x,y) on [0,2] × [0,3]. Only the top and right edges contribute.
theorem identity_flux :
    (∫ _ : ℝ in (0)..2, (3 : ℝ)) - (∫ _ : ℝ in (0)..2, (0 : ℝ)) +
    ((∫ _ : ℝ in (0)..3, (2 : ℝ)) - (∫ _ : ℝ in (0)..3, (0 : ℝ))) = 12 := by
  have h := rectangle_flux Prod.fst Prod.snd
    (fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ)
    (fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ)
    0 2 0 3 (fun _ => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)
    (fun _ => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt) continuous_const
  refine h.symm.trans ?_
  norm_num [intervalIntegral.integral_const, smul_eq_mul]

end Portfolio
