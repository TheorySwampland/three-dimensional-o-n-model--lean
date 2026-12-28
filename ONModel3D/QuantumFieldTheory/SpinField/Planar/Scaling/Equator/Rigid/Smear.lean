module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Height

/-! A physical network is needed for each fixed past tip. Only one
real axis graph and a single sequence of actual spatial smearings are
used on the entire interval of future tips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Filter Set UniqueCFT.Geometry.Sector
open UniqueCFT.Geometry.Cone (vertical)
open scoped Topology Real

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N : Network E} {A : ℝ → ClosedSubmodule ℝ H} {T e : ℝ} {x : H}
    {y : ℕ → E} {energy : ℕ → ℝ}

theorem Chart.smearing (h : Chart N)
    (hm : MonotoneOn A (Ici T)) (hx : x ∈ A T) (hi : ∀ u, T ≤ u → FiniteForm (A u) x)
    (he : Tendsto energy atTop (𝓝 e)) (ha : ∀ n, Constants N (y n))
    (hs : ∀ n, Supports N (y n) T (energy n))
    (hu : ∀ u, T < u → ∃ V : H →ₗᵢ[ℂ] E,
      (∀ z ∈ A u, V z ∈ N (cone (vertical u))) ∧ Tendsto y atTop (𝓝 (V x))) :
    Smearing (fun u => form (A u) x) T e :=
  smearing_of_graph (B := fun u => N (cone (vertical u))) hm hx hi he
    (fun n => h.disk (ha n) (hs n)) (fun _ ht n => ⟨h.vertical_mem (hs n) ht.le,
      Endpoint.finite (h.vertical_endpoint (hs n) ht.le)⟩) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
