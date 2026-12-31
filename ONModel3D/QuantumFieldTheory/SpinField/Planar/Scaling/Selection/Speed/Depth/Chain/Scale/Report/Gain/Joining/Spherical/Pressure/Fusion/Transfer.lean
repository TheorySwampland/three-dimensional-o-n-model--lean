module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Exchange

/-! Combine the two graphs. The first tests whether replacement is
permitted. The second determines the occupied cells of each new
activity after those replacements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion

open Reference Finset Translation.Vacuum
open scoped Classical

variable {I J X Y A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {G : Gas I} {H : Gas X} {S : Finset I} {T : Finset (Finset X)}
    {φ : A →ₗ[ℂ] ℂ} {ψ : B →ₗ[ℂ] ℂ}

namespace Registration

variable {F : Gas (Atom I)} {rank : I → ℕ}
    {U : I → Finset Y} {N : Y → Finset Y} {d : I → ℕ} {b : ℝ}
    {a : I → ℂ} {V : I → A}

theorem transfer (r : Registration (blocks F) (Translation.Vacuum.next F G S) H T J)
    (h : Local G S U N d b a) (hr : Set.InjOn rank ↑S) (hf : Tracks G F)
    {W : J → A}
    (he : Exchange (blocks F) (Translation.Vacuum.next F G S)
      (activity G rank S a V) (r.original W) φ)
    {Y : Finset X → B}
    (hy : ∀ c ∈ (blocks H).families T, φ (∏ i ∈ c, r.result W i) = ψ (∏ i ∈ c, Y i)) :
    φ (G.partition V S) =
      Complex.exp (Logarithm.value G rank a S) * ψ ((blocks H).partition Y T) := by
  rw [h.transfer hr hf,map_smul,smul_eq_mul,commute he.family,r.partition,commute hy]

end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
