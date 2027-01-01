module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Weight

/-! The measured rows carry the transpose action, including their fixed unit corrections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity

open Network Network.Flow Critical
open Eliminate (Label low averaged)
open Mixed (Graph)
open Mark (negative)
open Mark.Orbit (polarity)
open Letter.Period.Magnetic (N)
open Registration Registration.Patch
open Registration.Arm (Anchor)
open scoped Classical

variable {κ I : Type} [Fintype κ] {Q : FieldLaw 2} {Δ p₀ : ℝ}
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p₀))
    {F : Frame κ} {b : Mark.Book κ} {v : κ → Mobius.Table.Outside →₀ ℝ}
    (hF : F.ends = b.ends) (hr : b.right = averaged s.system s.orthogonal e v)
    {M : Model F} {K H r : ℝ} {u : I → Atlas.Space} {x : I} {t ρ : Spacing}
    (h : Ready M K t) (hk : K = 4*M.radius) (a : UnitAt F K r ρ)
    (z : Anchor (u x)) (L : Patch.Local M u x r H)
    (hh : ∀ g, M.Valid u (32*r) {x} g → polarity negative g.word * L.read g = L.read g)

include hF hr hh in
theorem matrix_sign (δ : ℝ) (y : M.support u r {x}) :
    matrix h hk a z L δ (restricted M u r x y) =
      U s e (matrix h hk a z L δ y) := by
  funext j
  have ht (q : M.support u r {x}) (i : κ) :
      matrix h hk a z L δ q i =
        ∑ n, F.ends.left i n * (correction F t δ n * read h hk a z n L q) := by
    change row h hk a z L δ i q = _
    rw [row,_root_.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => by rw [_root_.smul_apply,smul_eq_mul,mul_assoc]
  simp only [U_apply,ht]
  rw [← rows s e hF hr (fun n => correction F t δ n * read h hk a z n L y)]
  exact Finset.sum_congr rfl fun n _ => by
    rw [test_read h hk a z hh n y,mul_left_comm (correction F t δ n)]

theorem readings_sign {n : ℕ} (A : Fin n → N Graph →L[ℝ] κ → ℝ) (y : N Graph)
    (hA : ∀ i, A i (neg y) = U s e (A i y)) (j : ℤ) :
    Arm.readings A (neg y) j = U s e (Arm.readings A y j) := by
  simp only [Arm.readings,_root_.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Arm.entry_apply,Arm.entry_apply]
  split
  · exact hA i
  exact (map_zero _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
