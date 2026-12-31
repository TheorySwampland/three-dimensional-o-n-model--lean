module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Daughter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Advance

/-! Estimate the mixed fine reading against every sign on the
entire coarse word. Summing over the children costs one cell volume.
The joint law can use any private implementation of the output rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Finset Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Trial (Joint)
open Draw (Tape Cell)
open Real (exp log)
open scoped Classical

open Meet.Restart.Layer (translate)
open Feedback (summed)
open Meet.Reading (project)
open Recovery.Layer.Band.Tree (combine group)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped RealInnerProductSpace

variable {A B U : Type} [Fintype B] {m n r R R' L L' : ℕ}
    {H : Word A m → Law B} {i : Site}

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] {p : Letters A} {F : ∀ k, Word A k → ℝ} {d D : ℝ}
    {K : Word A m → Law U} {b : U → B}

def coarseTest (p : Letters A) (H : Word A m → Law B) (f : Word B r → ℝ) : Hilbert p :=
  (Hilbert.tests p).expand (box (combine r m)) (lifted H f)

def dot (h : combine r m ≤ n) (hp : ∀ S x, 0 < entries p S x)
    (K : Word A m → Law U) (b : U → B) (f : Word B r → ℝ)
    (F : ∀ k, Word A k → ℝ) (a : ℕ) (v : Site) :=
  (Tile.experiment h hp K).mean fun x =>
    f (lastWord b (Tile.record h x).1) *
      Reflect.partialField F a (Reference.shift v (Carrier.extend x.1))

theorem dot_error (h : combine r m ≤ n) (hh : Homogeneous p)
    (hp : ∀ S x, 0 < entries p S x)
    (hK : ∀ w (g : B → ℝ), (K w).mean (g ∘ b) = (H w).mean g)
    {f : Word B r → ℝ} (hf : ∀ y, |f y| = 1) (hd : 0 < d) (hF : Decays p 2 d D F)
    {a : ℕ} {v : Site} (hv : StatisticalMechanics.move v (box a) ⊆ box n) :
    |dot h hp K b f F a v - ⟪coarseTest p H f, translate hh v (summed p F)⟫| ≤
      D * exp (-(d*((a+1:ℕ):ℝ))) := by
  have he : dot h hp K b f F a v =
      ⟪coarseTest p H f,(Hilbert.tests p).expand (box n) (partialWord F a ∘ crop hv)⟫ := by
    unfold dot
    simp_rw [partial_crop hv]
    exact paired h hp hK f (partialWord F a ∘ crop hv)
  rw [he,abs_sub_comm,← inner_sub_right]
  have ht := crop_tail hh hv le_rfl hd hF
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (lifted_norm hp H hf)).trans ((Meet.Reading.Orbit.Moment.two_le le_rfl ht.1).trans ht.2))

theorem block_error (h : combine (8*R) m ≤ 8*R') (ha : Trial.Radius (width m) L' L)
    (hr : L ≤ R) (hi : i ∈ box (3*R+2*L)) (hh : Homogeneous p)
    (hp : ∀ S x, 0 < entries p S x)
    (hK : ∀ w (g : B → ℝ), (K w).mean (g ∘ b) = (H w).mean g)
    {f : Word B (8*R) → ℝ} (hf : ∀ y, |f y| = 1) (hd : 0 < d) (hF : Decays p 2 d D F) :
    |(∑ z ∈ box m, dot h hp K b f F (3*L') (Tape.point m i z)) -
      ⟪coarseTest p H f, translate hh (width m • i) (blockSum hh m (summed p F))⟫| ≤
        (box m).card * (D*exp (-(d*((3*L'+1:ℕ):ℝ)))) := by
  have he : translate hh (width m • i) (blockSum hh m (summed p F)) =
      ∑ z ∈ box m, translate hh (Tape.point m i z) (summed p F) := by
    rw [blockSum_apply,map_sum,← sum_attach (box m),attach_eq_univ]
    exact sum_congr rfl fun z _ => (translate_apply_add hh _ _ _).symm
  rw [he,inner_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using
    sum_le_sum (s := box m) (fun _ hz => dot_error h hh hp hK hf hd hF (room h ha hr hi hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
