module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Exclude

/-! The slices have finite propagation in the physical radial weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Reference Translation.Vacuum Finset
open Real (exp)
open Projection (Canvas)
open scoped Classical

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Layer V} [Fintype g.X] {c : Canvas g.X}
    {G : Finset g.X → Type}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℂ (G s)]
    {d : Finset g.X → ℕ} {D R C L : ℝ} {N : g.X → Finset g.X}
    {a : ∀ s, G s →L[ℂ] ℂ}
    {ι : V →L[ℝ] ↥(c.space ℂ G)}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : Layer W}
    {J : Type} {F : Gas g.Item}
    {r : Fusion.Registration (blocks F) (Translation.Vacuum.next F g.G g.S) h.H h.S J}
    {B : ℝ} {s : r.Sizing id d (D*(5*R)) B}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : J → Type} [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℂ (P j)]
    {v : Space.Vacuum g c a ι d N D} {p : Space.Vacuum.Parameters (g := g) N D R C L}

open Fusion
variable [Fintype h.X] {d' : Canvas h.X}
    {G' : Finset h.X → Type}
    [∀ i, NormedAddCommGroup (G' i)] [∀ i, NormedSpace ℂ (G' i)]

open Space (Label Decoder)
open Projection (height)

variable [∀ i, CompleteSpace (G' i)] (b : Label v p s E P)
    (o : Decoder d' s P G') (ht : Tracks g.G F)
    (hs : Cauchy.price R (2*(2*B)) ≤ C)

variable {src : g.X → ℝ} {tgt : h.X → ℝ} (hr : Reach r src tgt s.l)

include hr in
theorem cone (k : ℕ) :
    Cone src tgt k (slice (b.combine o ht hs) k) where
  localize y i _ hy x w he := by
    unfold Distance.slice
    erw [map_sum,map_sum]
    refine sum_congr rfl fun t ht' => ?_
    obtain ⟨hm,_,hk⟩ := group_mem (b.combine o ht hs) ht'
    by_cases hi : i = t.biUnion r.site
    · subst i
      rw [← hk] at he
      exact congrArg (d'.atSet ℂ G' _) (equal_at b o ht hs hr hm hy he)
    erw [outside b o ht hs hi x,outside b o ht hs hi w]
  extent y i _ hy hu x := by
    unfold Distance.slice
    erw [map_sum]
    refine sum_eq_zero fun t ht' => outside b o ht hs ?_ x
    intro hi
    subst i
    obtain ⟨hm,_,hk⟩ := group_mem (b.combine o ht hs) ht'
    rw [← hk] at hu
    exact hu.not_ge (hr.extent hm hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
