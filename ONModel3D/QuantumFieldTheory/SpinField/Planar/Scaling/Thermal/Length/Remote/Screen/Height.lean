module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Screen
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local.Region

/-! Each ordinary endpoint pays its own height test. A common
prefix is charged only if all endpoints of its small window pass,
so the grid of height cells does not have to match the windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

open Critical NonGaussian
open Budget (Segment)
open Current.Twist.Row.Jump (tile mem_tile tile_subset)
open NonGaussian.Height (point enlarged center)
open NonGaussian.Height.Wave (Space)
open scoped ENNReal Classical

variable {I Ω : Type} {s t L n : ℕ} {x y z : Site} {K A a : ℝ}

theorem enlarged_of_sub (hK : 2 ≤ K) (hx : x-y ∈ box (2^n)) : enlarged K n y x := by
  have hm := NonGaussian.Height.Local.near (Bridge.Prediction.mem_region.mpr hx)
  rw [Nat.cast_pow,Nat.cast_two] at hm
  refine ((NonGaussian.Height.inside_cell n y).trans hm).mono ?_
  nlinarith only [mul_le_mul_of_nonneg_right hK (show 0 ≤ (2:ℝ)^n by positivity),
    show 0 < (2:ℝ)^n by positivity]

theorem tile_distance (hz : x-z ∈ box (L*t)) (hy : y ∈ tile t z) :
    x-y ∈ box ((L+3)*t) := by
  rw [mem_box_norm,show x-y = x-z-(y-z) by abel,Nat.add_mul,Nat.cast_add]
  exact (norm_sub_le _ _).trans (add_le_add (mem_box_norm.mp hz)
    (mem_box_norm.mp (mem_tile.mp hy)))

def prices (Z : Set Site) (loc : Option I → Site) (P : Site → I)
    (a K A : ℝ) (J : List Segment) (F G : Segment → Ω → Space → ℝ)
    (ω : Ω) (i : Site) (w : List (Option I)) : ℝ≥0∞ :=
  if i ∈ Z then NonGaussian.Height.weight a J (NonGaussian.Height.test loc K A F G) (some (P i)) w ω else 0

variable {p : I → Site} {loc : Option I → Site} {Y : Site → I}
    {J : List Segment} {F G : Segment → Ω → Space → ℝ} {ω : Ω}
    {Z : Set Site}

theorem stable (hL : (L+3)*t ≤ 2^n) (hs : 6*t ≤ s) (hK : 2 ≤ K)
    (ho : ∀ e ∈ J, n ≤ e.u ∧ e.u ≤ e.v)
    (hp : ∀ i, loc (some i) = p i) (hy : ∀ i ∈ box (3*s), p (Y i) = i) :
    Stable p s t L (prices Z loc Y a K A J F G ω) := by
  intro z hz i hi u j hj v
  have hi' := hy i (tile_subset hs hz hi)
  have hd : loc j - loc (some (Y i)) ∈ box (2^n) := by
    cases j with
    | none => exact False.elim hj
    | some x =>
      rw [hp,hp,hi']
      exact Cut.box_subset hL (tile_distance hj hi)
  unfold prices
  split
  · rw [show u ++ j :: v = (u ++ [j]) ++ v by simp]
    exact NonGaussian.Height.weight_at_arrival hK ho rfl ⟨j,by simp,enlarged_of_sub hK hd⟩
  · rfl

/-- A height profile near an active tile. The error is measured
in the old gradient unit. The estimates are only needed on
labels adjacent to selected records. -/
structure Accurate (φ : Site → ℝ) (Z : Set Site) (A : ℝ)
    (J : List Segment) (F G : Segment → Space → ℝ) (t : ℕ) : Prop where
  bound : ∀ i ∈ Z, ∀ e ∈ J, ∃ E D : ℝ,
    (∀ x, enlarged 8 e.v i x → |φ x - F e (point x)| ≤ E) ∧
    (∀ y, y-i ∈ box (4*t) → F e (point y) ≤ F e (center e.u i) + D) ∧
    2*E+D ≤ A*(2:ℝ)^e.u * G e (center e.v i)

variable {φ : Site → ℝ} {cap : ℝ}

theorem preserves (hL : 4*t ≤ 2^n) (hs : 6*t ≤ s) (hK : 2 ≤ K)
    (ho : ∀ e ∈ J, n ≤ e.u ∧ e.u ≤ e.v)
    (hp : ∀ i, loc (some i) = p i) (hy : ∀ i ∈ box (3*s), p (Y i) = i)
    (ha : Accurate φ Z A J (fun e => F e ω) (fun e => G e ω) t)
    (hZ : ∀ x, 0 ≤ φ x → φ x < cap → ∀ i, x-i ∈ box (4*t) → i ∈ Z) :
    Preserves p s t φ cap (prices Z loc Y a K A J F G ω) := by
  intro u y hu hm hy₀ hy₁ z hz hzy i hi
  have hxy : p y-i ∈ box (4*t) :=
    tile_distance (L := 1) (by simpa only [one_mul] using hzy) hi
  have hxy' := Cut.box_subset hL hxy
  have hi' := hZ _ hy₀ hy₁ _ hxy
  have hi₀ : loc (some (Y i)) = i := (hp _).trans (hy i (tile_subset hs hz hi))
  rw [prices,ite_eq_left hi']
  refine NonGaussian.Height.weight_eq_one (fun e he => ?_)
  obtain ⟨E,D,he₁,he₂,he₃⟩ := ha.bound i hi' e he
  change NonGaussian.Height.screen loc K A e (F e ω) (G e ω (center e.v (loc (some (Y i)))))
    (loc (some (Y i))) (u ++ [some y])
  rw [hi₀]
  obtain ⟨hn,hv⟩ := ho e he
  have h₁ : enlarged K e.u i (loc (some y)) := by
    rw [hp]
    exact NonGaussian.Height.enlarged_nested hK hn (enlarged_of_sub hK hxy')
  have h₂ : enlarged 8 e.v i (p y) :=
    NonGaussian.Height.enlarged_nested (by norm_num) (hn.trans hv) (enlarged_of_sub (by norm_num) hxy')
  have h₃ (j : Option I) (hj : j ∈ u ++ [some y]) : φ (loc j) ≤ φ (p y) := by
    rcases List.mem_append.mp hj with hj|hj
    · cases j with
      | none => exact (hu _ hj rfl).elim
      | some j => rw [hp]; exact hm j hj
    rw [List.mem_singleton.mp hj,hp]
  refine NonGaussian.Height.first_of_forall (by simp) h₁ (fun j hj hv => ?_)
  have h₄ := (abs_le.mp (he₁ _ hv)).1
  have h₅ := (abs_le.mp (he₁ _ h₂)).2
  have h₆ := he₂ _ hxy
  linarith only [h₃ _ hj,h₄,h₅,h₆,he₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen
end
