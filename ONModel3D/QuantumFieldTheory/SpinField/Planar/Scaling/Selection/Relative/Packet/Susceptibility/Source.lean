module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Susceptibility.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Tangent

/-! Absolute convergence of the actual conditional covariance
identifies its mean with a lattice sum of differences of two
ordinary pairings. No test of an infinite signed density is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Susceptibility

open Critical Filter MeasureTheory Reference Meet.Reading Meet.Reading.Orbit
open LocalTest Insertion Insertion.Variation
open Meet.Restart.Layer (shiftMap average)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {ι : Type} [DecidableEq ι] {e : Estimates hk}
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

open Meet.Restart.Layer (unitTest reverse_mean)

theorem pair_mean (e : Estimates hk) (f g : regular hk) :
    average hk (times f g) = ⟪f.val,g.val⟫ := by
  have h : times f (unitTest e) = f :=
    (times_comm _ _).trans (LinearMap.congr_fun (multiply_one e) _)
  change ⟪(unitTest e).val,(times f g).val⟫ = _
  rw [times_inner,h]

theorem connected (ht : T 0 = reverse e) (f g : regular hk) :
    (source hk).law (covariance T f g 0).val =
      ⟪f.val,g.val⟫ - ⟪(reverse e f).val,(reverse e g).val⟫ := by
  change average hk (covariance T f g 0) = _
  rw [covariance,convolve,show Finset.HasAntidiagonal.antidiagonal (0 : ι →₀ ℕ) = {(0,0)} from rfl,
    Finset.sum_singleton,ht,map_sub,reverse_mean,pair_mean e,pair_mean e]

theorem response (he : Screen e) (hh : Homogeneous q) {h : Row ι hk} {h₀ : h 0 = 0}
    (hT : Approaches (finiteWeights e h h₀) cubes.box T) {d : ι →₀ ℕ}
    (hd : d.degree = 1) (f : regular hk) :
    HasSum (fun i : Site =>
      ⟪f.val,(shiftMap hk hh i (h d)).val⟫ -
        ⟪(reverse e f).val,(reverse e (shiftMap hk hh i (h d))).val⟫)
      (average hk (T d f)) := by
  obtain ⟨_,G,hG,hc⟩ := absolute he hh hT f (h d) 0
  have hu := hc.tends.add (tendsto_const_nhds (x := G.val))
  simp only [sub_add_cancel,zero_add] at hu
  have hx : G = T d f := by
    apply Subtype.ext
    exact tendsto_nhds_unique hu ((hT d f).congr fun n =>
      congrArg Subtype.val (finite e h h₀ hd n (cubes.box n) f))
  rw [hx] at hG
  exact ((source hk).law.hasSum hG).congr_fun fun i => (connected hT.start f _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Susceptibility
end
