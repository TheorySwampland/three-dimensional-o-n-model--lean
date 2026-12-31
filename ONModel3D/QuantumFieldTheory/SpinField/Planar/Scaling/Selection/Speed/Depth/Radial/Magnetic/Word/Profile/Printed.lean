module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Expression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Ready

/-! Only separated ordinary words of the printed family are compared.
Their arc limits determine each wall inverse and then the value of the
entire marked program, with the signed coefficients at the base exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset Filter WordJet PowerSeries Network Magnetic.Word.Geometry
open Network.Flow.Mark (Book)
open scoped Topology

variable {σ : Type*} {X κ J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {l : Filter σ} {k : ℕ} {v : FormalMultilinearSeries ℝ ℝ X}
    {F : Flow.Frame κ} {b : Book κ} {L : Flow.Mark.Space J →ₗ[J] J}
    {V : Module.End J (κ → J)} {R : Flow.Family → J} {ε : ℝ}
    {φ : J →+* PowerSeries ℂ}

omit [Fintype κ] [DecidableEq κ] in
theorem map_finish {α β : Type} (hφ : ∀ x : ℝ, φ (algebraMap ℝ J x) = C (x:ℂ))
    (D : Cut.Program α β) (g : Cut.Slot α β → J) :
    φ (D.finish (algebraMap ℝ J) g) = D.finish Follows.embed (φ ∘ g) := by
  simp only [Cut.Program.finish,map_sum,map_mul,map_multiset_prod,Multiset.map_map,hφ]
  rfl

omit [Fintype κ] [DecidableEq κ] in
theorem map_mean {α β : Type} (hφ : ∀ x : ℝ, φ (algebraMap ℝ J x) = C (x:ℂ))
    (D : Cut.Program α β) (g : Multiset α → J) :
    φ (D.mean (algebraMap ℝ J) g) = D.mean Follows.embed (φ ∘ g) := by
  simp only [Cut.Program.mean,map_sum,map_mul,hφ]
  rfl

variable (t : F.Tone)
    {g : σ → Multiset (Cut.Atom (Contact.form t)) → X → Direction}

omit [Fintype κ] [DecidableEq κ] in
def wordAt (b : Book κ) (L : Flow.Mark.Space J →ₗ[J] J)
    (w : Multiset (Cut.Atom (Contact.form t))) : J :=
  L (w.map (Flow.Mark.token J ∘ b.labels F.ratio (scene t))).prod

set_option maxHeartbeats 1000000 in
theorem printed (hv : v 0 = 0) (hφ : ∀ x : ℝ, φ (algebraMap ℝ J x) = C (x:ℂ))
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (hm : Margin ε b.inner b.outer)
    (hR : b.Printed L V F R)
    (hV : ∀ i : Diagram.Chain (Contact.form t), ∀ j < (Contact.form t).2.2 i + 1,
      Tracks.Right k ((b.matrixAt L F (scene t) i j).map φ) ((Matrix.of (Book.entry V)).map φ))
    (hg : ∀ s w, Arm.Graded (g s w))
    (h : ∀ w, Safe F.ratio.val ε (scene t) w →
      Tracks l k (fun s => path v (g s w)) (φ (wordAt t b L w))) :
    Tracks l k (fun s => path v ((b.scheme (Contact.form t)).series (g s)
      F.protect F.ratio.val (scene t))) (φ (R t.val.val)) := by
  have hx : Diagram.Valid F.protect F.ratio.val (scene t) :=
    Flow.valid_draw (one_lt_two.trans_le hA).le (one_le_pow₀ F.period_gt.le)
      hB (fun _ => rfl) t.val.property.1
  let S := b.scheme (Contact.form t)
  let D := S.program F.protect F.ratio.val (scene t)
  let G := Cut.Free.slot L (b.labels F.ratio (scene t)) (Book.key V (s := Contact.form t))
  have H (w) (hw : Safe F.ratio.val ε (scene t) w) :
      Follows l v k (fun s => g s w) (φ (wordAt t b L w)) :=
    ⟨fun s => hg s w,h w hw⟩
  rw [hR t.val.val t.val.property.1 t.property,map_finish hφ]
  refine (Follows.finish hv (g := fun s x u => S.slot (g s) u x) (G := φ ∘ G) D ?_).limit
  intro u e he
  have hu := (hm.program b.base hx hA hB b.small).factors u e he
  rcases e with w | ⟨i,j,m,n⟩
  · exact H w hu
  change j < (Contact.form t).2.2 i + 1 at hu
  let W := S.wall i j
  refine Follows.inverse hv (A := fun s x => W.matrix C (fun w => g s w x))
    (fun y z => ?_) (hV i j hu) m n
  rw [Matrix.map_apply,Book.matrixAt,Cut.Wall.matrix,Matrix.of_apply,map_mean hφ]
  exact Follows.mean hv ((W.outside y).mul (W.inside z)) (fun q =>
    H _ (hm.gram b.base F.ratio.property b.small (scene t) i j hu y z q))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
