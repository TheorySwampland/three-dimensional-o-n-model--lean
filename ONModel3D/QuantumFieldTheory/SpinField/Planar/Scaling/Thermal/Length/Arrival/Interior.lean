module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Connect

/-! Inside the first entrance cube it suffices to keep just the
unweakened inner graph. No lower bound at either external root is
needed for the connection estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival

open Critical NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)

variable {β D c d K : ℝ} {N i t : ℕ} {z : Site} {a b : ↥(box N)}
  {q : ↥(box N) → ℝ}

/-- A deterministic inner graph, independent of the incoming path. -/
def inside (N : ℕ) (z : Site) (t : ℕ) (x : ↥(box N)) : ℝ :=
  if x.val-z ∈ box t then 1 else 0

def Interior (hb : 0 ≤ β) (d : ℝ) (N i t : ℕ) (z : Site) : Prop :=
  ∀ x ∈ box (3*t), ∀ y ∈ box (3*t), d * g β i ≤
    response (freeGraph hb (box N)) (inside N z (11*t)) (place N z x) (place N z y)

theorem interior_connect (hb : β ∈ Set.Icc (betaChi / 2) betaChi)
    (hd : Density D c) (hc : 0 < c) (hd' : 0 < d)
    (hm : (2 : ℝ)^i * m β ≤ D) (hi : 2^i ≤ t)
    (hs : ∀ x ∈ box (3*t), z+x ∈ box N)
    (he : Entered (freeGraph (in_band hb).1.le (box N)) 1 (cube z (11*t)) a q)
    (hl : Interior (in_band hb).1.le d N i t z) (b : ↥(box N)) :
    product (freeGraph (in_band hb).1.le (box N)) q a b (box (3*t)) (place N z) ≤
      (16 * (4 * slidingConstant / c)^2 / d) *
        response (freeGraph (in_band hb).1.le (box N)) q a b * g β i := by
  have hβ := in_band hb
  let G := freeGraph hβ.1.le (box N)
  let F := place N z
  have hg : 0 < g β i := free_axial_pos hβ.1 _
  have hχ := positive hβ (2*(3*t))
  have hf : Set.InjOn F (box (3*t)) := by
    intro x hx y hy heq
    have hh := congrArg Subtype.val heq
    rw [show F = place N z from rfl,place_eq hs x hx,place_eq hs y hy] at hh
    exact add_left_cancel hh
  have hq : inside N z (11*t) ≤ q := by
    intro x
    unfold inside
    split
    · next hx => exact (he.intact x hx).ge
    · exact he.nonnegative x
  have hq' (x : Site) (hx : x ∈ box (3*t)) : q (F x) = 1 := by
    refine he.intact _ ?_
    rw [cube,show F = place N z from rfl,place_eq hs x hx,add_sub_cancel_left]
    exact Cut.box_subset (show 3*t ≤ 11*t by omega) hx
  have hl' (x : Site) (hx : x ∈ box (3*t)) (y : Site) (hy : y ∈ box (3*t)) :
      d * g β i ≤ response G q (F x) (F y) :=
    (hl x hx y hy).trans (response_mono G hq _ _)
  have hr (y : Site) (hy : y ∈ box (3*t)) :
      (∑ x ∈ box (3*t), response G q (F x) (F y)) ≤ X β (2*(3*t)) := by
    refine le_trans (Finset.sum_congr rfl fun x _ => response_comm G q (F x) (F y)).le ?_
    exact row_bound hβ he.decrease (place_eq hs) y hy
  have hs' : 1 ≤ 2^i := one_le_pow₀ one_le_two
  have hC := slidingConstant_pos
  have hu : X β (2*(3*t)) / (box (3*t)).card ≤ (4 * slidingConstant / c) * g β i := by
    refine (row_size hβ hs' (show 2^i ≤ 3*t by omega)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd β hb (2^i) hs' ?_) (by positivity))
    · rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']
    · simpa only [Nat.cast_pow,Nat.cast_two] using hm
  apply le_of_mul_le_mul_left _ (mul_pos hd' hg)
  refine (product_connect G (mul_pos hd' hg) hχ _ F hf hq' hl' hr a b).trans ?_
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) (by norm_num : (0:ℝ) ≤ 16))
    (response_nonneg G q a b)).trans_eq (by unfold G; field_simp)

theorem product_nonneg {I E α : Type} [Fintype I] [Fintype E] (G : NonGaussian.Bridge.Graph I E)
    (q : I → ℝ) (a b : I) (S : Finset α) (F : α → I) : 0 ≤ product G q a b S F := by
  unfold product
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (response_nonneg ..) (response_nonneg ..))

/-- Linearization on the very same remaining graph as the ordinary
path. The reach estimate is the only path-dependent assumption. -/
def Reach (hb : 0 ≤ β) (K : ℝ) (N i t : ℕ) (z : Site) (b : ↥(box N)) : Prop :=
  let G := freeGraph hb (box N)
  ∀ j q, Entered G 1 (cube z (11*t)) j q →
    (visit G q j b (cube z t)).toReal * g β i ≤
      K * product G q j b (box (3*t)) (place N z)

theorem ordinary_of_interior (hb : β ∈ Set.Icc (betaChi / 2) betaChi)
    (hd : Density D c) (hc : 0 < c) (hd' : 0 < d)
    (hm : (2 : ℝ)^i * m β ≤ D) (hi : 2^i ≤ t)
    (hs : ∀ x ∈ box (3*t), z+x ∈ box N)
    (hl : Interior (in_band hb).1.le d N i t z)
    (hr : Reach (in_band hb).1.le K N i t z b)
    {U : ℝ} (hK : K ≤ U) (hU : 16 * (4 * slidingConstant / c)^2 / d ≤ U) :
    Ordinary (in_band hb).1.le U N i t z b := by
  intro j q he
  refine ⟨(hr j q he).trans (mul_le_mul_of_nonneg_right hK (product_nonneg ..)),
    (interior_connect hb hd hc hd' hm hi hs he hl b).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU (response_nonneg ..))
    (free_axial_pos (in_band hb).1 _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival
