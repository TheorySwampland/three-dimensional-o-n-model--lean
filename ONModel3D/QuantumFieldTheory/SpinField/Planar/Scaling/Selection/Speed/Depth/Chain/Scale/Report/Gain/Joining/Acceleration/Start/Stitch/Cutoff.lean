module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Forest

/-! Read a sequence of cutoffs through every transformed contraction. Only the base and total entries are needed for the weak limit. -/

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

def totals {E : Type} [CommRing E] (ι : Type) :
    Branch E ι →* Branch E Sphere where
  toFun q := ⟨q.base,q.total,0,0,fun _ => 0,fun _ => 0⟩
  map_one' := rfl
  map_mul' p q := by
    refine Branch.ext rfl rfl ?_ ?_ ?_ ?_
    · change 0 = 0*q.base+p.base*0
      simp
    · change 0 = 0*q.base+p.base*0
      simp
    · funext
      change 0 = 0*q.base+p.base*0
      simp
    funext
    change 0 = 0*q.base+p.base*0
    simp

def Follows (v : ℕ → Vector → Branch (Space J) ι) (x : Branch (Space J) ι) :=
  Letter.Period.Magnetic.Insertion.Clip.Track (J := J) (fun n y => totals ι (v n y)) (totals ι x)

theorem follows_product {α : Type} {s : Finset α}
    {f : α → ℕ → Vector → Branch (Space J) ι} {g : α → Branch (Space J) ι}
    (hf : ∀ i ∈ s, Follows (f i) (g i)) :
    Follows (fun n y => ∏ i ∈ s, f i n y) (∏ i ∈ s, g i) := by
  simp only [Follows,map_prod]
  exact Letter.Period.Magnetic.Insertion.Clip.Track.prods _ (f := fun i n y => totals ι (f i n y)) (g := fun i => totals ι (g i)) hf

include hK hC

theorem follows_pass (hv : Follows v x) (q : Sphere) (k : ℕ → Vector → Bool) (j : Bool)
    (i : ι) :
    Follows (fun n y => (screen b D L (K n y) (C n y) u z q).wall.pass (k n y) i (v n y))
      ((screen b D L H D₁ u z q).wall.pass j i x) := by
  have hb (n y) : (v n y).base = x.base := hv.1 n y
  constructor
  · intro n y
    change (screen b D L (K n y) (C n y) u z q).wall.erase (v n y).base =
      (screen b D L H D₁ u z q).wall.erase x.base
    rw [hb]
    rfl
  intro V
  let r := screen b D L H D₁ u z q
  let E : Module.End J (Space J) := {r.wall.erase with
    map_smul' := fun c s => r.erase_smul s c}
  let front := fun i => lift J u z (b.front J q i)
  let rear := fun i => lift J u z (b.rear J q i)
  change Approach Set.univ (fun n y => V (E (v n y).total +
      -(∑ i, (∑ l, Book.entry D i l * K n y (rear l * (v n y).base)) • front i) +
      ∑ i, (∑ l, C n y i l * L (rear l * (v n y).base)) • front i))
    (V (E x.total +
      -(∑ i, (∑ l, Book.entry D i l * H (rear l * x.base)) • front i) +
      ∑ i, (∑ l, D₁ i l * L (rear l * x.base)) • front i))
  simp only [hb,← sub_eq_add_neg,map_add,map_sub,map_sum,map_smul,smul_eq_mul]
  have hm i := Approach.sum univ fun l _ => (hK (rear l * x.base)).left (Book.entry D i l)
  have hi i := Approach.sum univ fun l _ => (hC i l).right (L (rear l * x.base))
  exact ((hv.2 (V.comp E)).sub
    (Approach.sum univ fun i _ => (hm i).right (V (front i)))).add
    (Approach.sum univ fun i _ => (hi i).right (V (front i)))

theorem follows_segment (hv : Follows v x) (q : Sphere) (B : Spacing)
    (k : ℕ → Vector → ℕ → Bool) (j : ℕ → Bool) (e : ℕ → ι) (m : ℕ) :
    Follows (fun n y => segment b D (C n y) L (K n y) z u q B (k n y) e (v n y) m)
      (segment b D D₁ L H z u q B j e x m) := by
  induction m with
  | zero => exact hv
  | succ m ih =>
    exact follows_pass b D L hK hC z u ih (Book.sphere B q m)
      (fun n y => k n y m) (j m) (e m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
