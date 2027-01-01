module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Graph

/-! The cutoff integral of a whole mixed program converges for every test of the differentiated coefficient, with the side of each mark selected independently at every point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open Finset Network Network.Flow Network.Flow.Mark
open Letter.Period.Magnetic.Insertion.Tree (Branch Wall Template)
open Letter.Period.Magnetic.Insertion.Weak (Approach)
open Spherical Spherical.Mixed
open UniqueCFT.Rigidity.Profile (Vector)
open Critical (Spacing)
open scoped Classical

variable {κ ι J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ] (b : Book κ)
    (D : Module.End J (κ → J)) (L : Space J →ₗ[J] J)
    {H : Space J →ₗ[J] J} {D₁ : Matrix κ κ J}
    {K : ℕ → Vector → Space J →ₗ[J] J} {C : ℕ → Vector → Matrix κ κ J}
    (hK : ∀ x, Approach Set.univ (fun n y => K n y x) (H x))
    (hC : ∀ i j, Approach Set.univ (fun n y => C n y i j) (D₁ i j))
    {v : ℕ → Vector → Branch (Space J) ι} {x : Branch (Space J) ι}
    (z u : Atlas.Space)

open Diagram.Forest (children roots)

variable (F : Frame κ) {s : Diagram.Shape} (r p : Diagram.Data s)
    (f : Diagram.Chain s → Atlas.Space)
    (k : ℕ → Vector → Diagram.Chain s → ℕ → Bool)
    (j : Diagram.Chain s → ℕ → Bool) (e : Diagram.Chain s → ℕ → ι)

include hK hC

theorem follows_program :
    Follows (fun n y => program b D (C n y) L (K n y) F r p f z (k n y) e)
      (program b D D₁ L H F r p f z j e) := by
  have hv (m : ℕ) (i : Diagram.Branch s) :
      Follows (fun n y => build b D (C n y) L (K n y) F r p f z (k n y) e m i)
        (build b D D₁ L H F r p f z j e m i) := by
    induction m generalizing i with
    | zero => exact Letter.Period.Magnetic.Insertion.Clip.Track.leaf (1 : Space J)
    | succ m ih =>
      cases i with
      | inl i => exact Letter.Period.Magnetic.Insertion.Clip.Track.leaf (token J (p.1 i))
      | inr i =>
        simp only [build]
        have ht := follows_product (s := children F.protect F.ratio.val p univ (some (.inr i)))
          (f := fun l n y => build b D (C n y) L (K n y) F r p f z (k n y) e m l)
          (g := build b D D₁ L H F r p f z j e m) (fun l _ => ih l)
        exact follows_segment b D L hK hC z (f i) ht (r.2 i) F.ratio
          (fun n y => k n y i) (j i) (e i) (s.2.2 i+1)
  exact follows_product (s := roots F.protect F.ratio.val p univ)
    (f := fun i n y => build b D (C n y) L (K n y) F r p f z (k n y) e
      (Fintype.card (Diagram.Branch s)) i)
    (g := build b D D₁ L H F r p f z j e (Fintype.card (Diagram.Branch s)))
    (fun i _ => hv _ i)

theorem total_limit (g : Graph) (Y : Atlas.Space) :
    Approach Set.univ
      (fun n y => (Template.read L (K n y)).total
        (output b D (C n y) L (K n y) F g z (Atlas.chart z y)))
      ((Template.read L H).total (output b D D₁ L H F g z Y)) := by
  have hm := follows_program b D L hK hC z F (draw (kinds g.word) g.word.2)
    (draw (kinds g.word) (g.place z).2) (chartOf g)
    (fun _ y => side F g (Atlas.chart z y)) (side F g Y) (number g)
  have hv : Approach Set.univ
      (fun n y => L (output b D (C n y) L (K n y) F g z (Atlas.chart z y)).total)
      (L (output b D D₁ L H F g z Y).total) := hm.2 L
  simp only [Letter.Period.Magnetic.Insertion.Tree.Reading.total,output_base]
  exact (hK _).add hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
