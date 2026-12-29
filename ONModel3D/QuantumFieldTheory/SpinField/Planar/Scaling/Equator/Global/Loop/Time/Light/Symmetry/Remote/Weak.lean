module

public import UniqueCFT.Conformal.Spectrum.Horizontal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.RectangleCollar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Weak
import UniqueCFT.Entropy.Planar.Net
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Push

/-! # Uniform convergence to vacuum coefficients in the remote commutants -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open Filter
open scoped Topology InnerProductSpace
open UniqueCFT.GNS.Spectrum.Completion (Generated)
open Lower.Contact (openSquare openSquare_open)
open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Set ℂ → VonNeumannAlgebra H}

private theorem square_mono {r R : ℝ} (h : r ≤ R) : openSquare 0 r ⊆ openSquare 0 R :=
  fun _ hx => ⟨hx.1.trans_le h, hx.2.trans_le h⟩

private theorem weak_remote (hg : Generated M) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, (n : ℝ) ≤ r n) (B : ℕ → H →L[ℂ] H)
    (hB : ∀ n, B n ∈ (M (openSquare 0 (r n))).commutant)
    (hbn : ∀ n, ‖B n‖ ≤ 1) :
    Edge.weak U B hbn ∈ (M Set.univ).commutant := by
  let W := Edge.weak U B hbn
  have hlocal (R : ℝ) : W ∈ (M (openSquare 0 R)).commutant := by
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro A hA
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    change ⟪x,A (W y)⟫_ℂ = ⟪x,W (A y)⟫_ℂ
    rw [← A.adjoint_inner_left]
    apply tendsto_nhds_unique_of_eventuallyEq
      (Edge.weak_inner U B hbn (A.adjoint x) y) (Edge.weak_inner U B hbn x (A y))
    obtain ⟨N,hN⟩ := exists_nat_ge R
    filter_upwards [(eventually_ge_atTop N).filter_mono hU] with n hn
    have hR : R ≤ r n := hN.trans ((by exact_mod_cast hn : (N : ℝ) ≤ n).trans (hr n))
    have hc := VonNeumannAlgebra.mem_commutant_iff.mp (hB n) A (hg.mono (square_mono hR) hA)
    rw [A.adjoint_inner_left, ← mul_apply_eq_comp, hc, mul_apply_eq_comp]
  let D : VonNeumannAlgebra H := UniqueCFT.Entropy.Planar.dual {W}
  have hle : M Set.univ ≤ D := by
    apply hg.generate _ _ isOpen_univ
    intro z _
    let R := max |z.re| |z.im|+1
    have hz : z ∈ openSquare 0 R := by
      exact ⟨by simpa [R] using (le_max_left |z.re| |z.im|).trans_lt (lt_add_one _),
        by simpa [R] using (le_max_right |z.re| |z.im|).trans_lt (lt_add_one _)⟩
    refine ⟨_,openSquare_open 0 R,hz,?_⟩
    intro X hX
    change X ∈ StarSubalgebra.centralizer ℂ ({W} : Set (H →L[ℂ] H))
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    intro Y hY
    obtain rfl := Set.mem_singleton_iff.mp hY
    exact ⟨(VonNeumannAlgebra.mem_commutant_iff.mp (hlocal R) X hX).symm,
      (VonNeumannAlgebra.mem_commutant_iff.mp (star_mem (hlocal R)) X hX).symm⟩
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro X hX
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp (hle hX) W (Set.mem_singleton W)).1.symm

/-- Every fixed matrix coefficient of a remote contraction is asymptotically
its vacuum coefficient times the corresponding coefficient of the identity. -/
theorem remote_matrix {Ω : H} (hΩ : ‖Ω‖ = 1) (hg : Generated M)
    (hir : ∀ A ∈ (M Set.univ).commutant, ∃ c : ℂ, A = c • (1 : H →L[ℂ] H))
    (x y : H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ B ∈ (M (openSquare 0 r)).commutant, ‖B‖ ≤ 1 →
      ‖⟪x,B y⟫_ℂ - ⟪x,y⟫_ℂ * ⟪Ω,B Ω⟫_ℂ‖ ≤ ε := by
  by_contra hf
  rw [eventually_atTop] at hf
  push Not at hf
  choose r hr B hB hbn hbad using (fun n : ℕ => hf (n : ℝ))
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let W := Edge.weak U B hbn
  obtain ⟨c,hc⟩ := hir W (weak_remote hg U hU r hr B hB hbn)
  have hxy : ⟪x,W y⟫_ℂ = ⟪x,y⟫_ℂ * c := by
    rw [hc, smul_apply, inner_smul_right]
    exact mul_comm c _
  have hvac : ⟪Ω,W Ω⟫_ℂ = c := by
    rw [hc, smul_apply, inner_smul_right]
    change c * ⟪Ω,Ω⟫_ℂ = c
    rw [inner_self_eq_norm_sq_to_K]
    simp [hΩ]
  have hlim : Tendsto (fun n => ‖⟪x,B n y⟫_ℂ - ⟪x,y⟫_ℂ * ⟪Ω,B n Ω⟫_ℂ‖) U (𝓝 0) := by
    simpa only [show Edge.weak U B hbn = W from rfl, hxy, hvac, sub_self, norm_zero] using
      ((Edge.weak_inner U B hbn x y).sub ((Edge.weak_inner U B hbn Ω Ω).const_mul ⟪x,y⟫_ℂ)).norm
  exact (not_le_of_gt hε) (ge_of_tendsto' hlim fun n => (hbad n).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
