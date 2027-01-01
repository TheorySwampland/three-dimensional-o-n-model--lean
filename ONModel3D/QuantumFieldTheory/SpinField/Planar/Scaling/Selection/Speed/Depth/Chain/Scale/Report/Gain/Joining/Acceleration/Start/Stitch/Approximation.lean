module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Printed

/-! The full family of opening terms converges weakly to the jet derivative of the original mixed graph, with no change in its finite pattern or nominal units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open Finset Network Network.Flow Network.Flow.Mark
open Letter.Period.Magnetic.Insertion.Tree (Branch Wall Template)
open Letter.Period.Magnetic.Insertion.Tree.Route (Words Adjacent Tangent Dual)
open Spherical Spherical.Mixed
open UniqueCFT.Rigidity.Arc (Jet)
open Critical (Spacing)
open scoped Classical

variable {κ ι : Type} {n : ℕ} [Fintype κ] (b : Book κ)
    {W : Letter.Period.Magnetic.Insertion.Tree.Route.Test (n+1)} {V H : Letter.Period.Magnetic.Insertion.Tree.Route.Test n}
    {D' : Module.End (Jet ℂ (n+1)) (κ → Jet ℂ (n+1))}
    {D : Module.End (Jet ℂ n) (κ → Jet ℂ n)} {C : Matrix κ κ (Jet ℂ n)}
    {x : Words (n+1)} {v d : Words n} (z u : Atlas.Space)

open Speed.Depth.Radial.Magnetic.Word
open Letter.Period.Magnetic.Print (Aligned change)
open Letter.Period.Magnetic.Insertion.Weak (Approach)
open UniqueCFT.Rigidity.Profile (Vector)
open Network.Flow.Room (markSet)

variable {R J : Type} [CommRing R] [Algebra ℝ R] [CommRing J] [Algebra ℝ J]
    {L : Space R →ₗ[R] R} {U : Space J →ₗ[J] J} {φ : R →+* J}

theorem graph_aligned (h : Aligned φ L U) (F : Frame κ) (g : Graph)
    (D : Module.End R (κ → R)) :
    φ (g.value z b L D F) = g.value z b U (change φ D) F := by
  rw [Graph.value,Graph.value,Graph.state,Graph.state,Source.finish,Source.finish,
    Source.slot_token,Source.slot_token,Cut.Program.finish_eq_sum,Cut.Program.finish_eq_sum]
  simp only [map_sum,map_mul,map_prod,h.scalar,h.slot]

variable {K : ℕ → Vector → Letter.Period.Magnetic.Insertion.Tree.Route.Test n}
    {T : ℕ → Vector → Matrix κ κ (Jet ℂ n)} (F : Frame κ) (g : Graph)
    (h : Adjacent W V H) (hd : Dual D' D C)
    (hK : ∀ x, Approach Set.univ (fun n y => K n y x) (H x))
    (hC : ∀ i j, Approach Set.univ (fun n y => T n y i j) (C i j))

include h hd hK hC

theorem graph_limit :
    Approach Set.univ (fun j y =>
      let t := output b D (T j y) V (K j y) F g z (Atlas.chart z y)
      let r := Template.read V (K j y)
      r.root t + ∑ i ∈ markSet g.word, r.edge t i)
      (Jet.dot n (g.value z b W D' F)) := by
  have hv := total_limit b D V hK hC z F g 0
  simp only [decompose] at hv
  rw [graph_dot b z h hd F g 0]
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
