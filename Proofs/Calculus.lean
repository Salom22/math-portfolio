import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow

open MeasureTheory
namespace Portfolio

-- Use the primitive x³. The endpoints can be in either order.
theorem cubic_change (a b : ℝ) :
    (∫ x in a..b, 3 * x^2) = b^3 - a^3 := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t^3) (3*x^2) x := by
    simpa using (hasDerivAt_id' x).fun_pow 3

  have hc : Continuous (fun x : ℝ => 3*x^2) :=
    continuous_const.mul (continuous_id.pow 2)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (hc.intervalIntegrable a b)

theorem unit_integral : (∫ x : ℝ in (0)..1, x^2) = 1/3 := by
  have h := cubic_change 0 1
  rw [intervalIntegral.integral_const_mul] at h
  norm_num at h
  rw [eq_div_iff (by norm_num : (3 : ℝ) ≠ 0), mul_comm]
  exact h

end Portfolio
