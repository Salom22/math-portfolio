import Mathlib.Analysis.BoxIntegral.Integrability

open MeasureTheory BoxIntegral
open scoped ENNReal
namespace Portfolio

abbrev Line := Fin 1 → ℝ

-- Only the sufficient direction of Lebesgue's criterion is needed here.
theorem riemann_of_ae (I : Box (Fin 1)) (f : Line → ℝ)
    (bound : ∃ C : ℝ, ∀ x ∈ Box.Icc I, ‖f x‖ ≤ C)
    (good : ∀ᵐ x ∂(volume.restrict (Box.Icc I)),
      ContinuousWithinAt f (Box.Icc I) x) :
    BoxIntegral.Integrable I IntegrationParams.Riemann f
      (volume : Measure Line).toBoxAdditive.toSMul := by
  exact BoxIntegral.integrable_of_bounded_and_ae_continuousWithinAt
    IntegrationParams.Riemann bound volume good

theorem continuous_riemann (I : Box (Fin 1)) (f : Line → ℝ)
    (hf : ContinuousOn f (Box.Icc I)) :
    BoxIntegral.Integrable I IntegrationParams.Riemann f
      (volume : Measure Line).toBoxAdditive.toSMul := by
  have bound := I.isCompact_Icc.exists_bound_of_continuousOn hf
  apply riemann_of_ae I f bound
  filter_upwards [ae_restrict_mem I.measurableSet_Icc] with x hx
  exact hf x hx

end Portfolio

namespace Portfolio

-- P indexes partitions. L and U are their lower and upper sums.
-- The refinement property is stated explicitly so the order argument
-- can be checked independently of a representation of partitions.
theorem darboux_gap {P : Type} [Nonempty P] (L U : P → ℝ)
    (cross : ∀ p q, L p ≤ U q)
    (refineBoth : ∀ p q, ∃ r, L p ≤ L r ∧ U r ≤ U q) :
    sSup (Set.range L) = sInf (Set.range U) ↔
      ∀ ε : ℝ, 0 < ε → ∃ p, U p - L p < ε := by
  obtain ⟨p₀⟩ := ‹Nonempty P›
  have above : BddAbove (Set.range L) := by
    refine ⟨U p₀, ?_⟩
    rintro _ ⟨p,rfl⟩
    exact cross p p₀
  have below : BddBelow (Set.range U) := by
    refine ⟨L p₀, ?_⟩
    rintro _ ⟨p,rfl⟩
    exact cross p₀ p

  constructor
  · intro he ε hε
    obtain ⟨l,hl,nearL⟩ := exists_lt_of_lt_csSup (Set.range_nonempty L)
      (show sSup (Set.range L) - ε/2 < sSup (Set.range L) by linarith)
    obtain ⟨u,hu,nearU⟩ := exists_lt_of_csInf_lt (Set.range_nonempty U)
      (show sInf (Set.range U) < sInf (Set.range U) + ε/2 by linarith)
    obtain ⟨p,rfl⟩ := hl
    obtain ⟨q,rfl⟩ := hu
    obtain ⟨r,h₁,h₂⟩ := refineBoth p q
    exact ⟨r, by linarith⟩
  · intro small
    apply le_antisymm
    · apply csSup_le (Set.range_nonempty L)
      rintro _ ⟨p,rfl⟩
      apply le_csInf (Set.range_nonempty U)
      rintro _ ⟨q,rfl⟩
      exact cross p q
    · by_contra! h
      obtain ⟨p,hp⟩ := small _ (sub_pos.mpr h)
      have hl := le_csSup above (Set.mem_range_self p)
      have hu := csInf_le below (Set.mem_range_self p)
      linarith

end Portfolio
