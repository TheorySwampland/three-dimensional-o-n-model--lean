module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Dense

/-! At order zero the formal magnetic labels recover the normalized
physical spin kernel on every separated configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary

open Critical Reference Stress Finset
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root (embed)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Equator.Rigid (normalizedKernel)
open Stress.Fusion.Odd
open Selection.Return.Local
open Smooth (Label totalEnergy kernel Available)
open Vertex (unit)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "τ" => residue a.drift M a.experiment.zero
local notation "K" => normalizedKernel Q

theorem origin (ha : Available s) (h : Vertex.Joint Q)
    (V : Band.Spectrum s 3) (p : Short.Spin.Seed v) (hf : Full K Δ)
    (hΔ : 0 ≤ Δ) (hd : Δ ≤ 3)
    (q : ℕ) (k : Fin q → Fin 2) (x : Short.Cloud q) (hx : Function.Injective x) :
    τ (kernel a M (Short.Spin.label V p ∘ k) (Short.region x)) = K q k x := by
  let P := Short.Spin.label V p ∘ k
  have hP : totalEnergy P = (q:ℝ)*Δ := by
    change (∑ _ : Fin q, Δ) = _
    simp
  refine dense a M ha P k hP ?_ (x := Short.region x) hx
  intro y hy hg
  have hr (i) : Represents (P i) (Magnet.state K Δ (k i)) := magnetic V p hf hd (k i)
  have hj : Function.Injective (fun i => embed (y i)) := by
    intro i j he
    apply hy
    funext t
    exact_mod_cast (show (y i t:ℝ) = y j t from congrFun he t)
  refine (identified a M ha h hr (fun _ => hΔ) hy (R := unit) ?_).trans
    (center v.system h hd k hj hg)
  simpa only [unit,one_add_one_eq_two] using hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary
end
