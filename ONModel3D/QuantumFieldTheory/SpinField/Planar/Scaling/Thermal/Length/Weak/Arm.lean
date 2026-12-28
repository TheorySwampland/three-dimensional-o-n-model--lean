module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Shell

/-! Single-root and one-arm inputs on the smaller cubes.
The first is an event in the actual finite positive field. Its
right side is a mean in the original graph with the field removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical StatisticalMechanics.PhaseDiagram NonGaussian NonGaussian.Bridge Arrival
open Ring.Patch (fixed magnet)
open NonGaussian (betaChi)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : Bridge.Graph V E) (p : V → Site) (P : Site → V) (x : V) (S : Finset V)
    (β H K : ℝ) (L s : ℕ)

def Arm : Prop :=
  ∀ y, (5 : ℝ)*s ≤ 4*‖p y‖ → ‖p y‖ ≤ 3*s → fixed g y S ≤ H * level β s

def row (z : Site) (r : ℕ) : ℝ :=
  ∑ v ∈ box r, response g 1 x (P (z+v))

/-- The thermal one-root estimate of `reheat/root.md` is tested here only
at the allowed cap itself and only for fields constant on one box. -/
def Hit : Prop :=
  ∀ r : ℕ, 1 ≤ r → (L+4)*r ≤ s → ∀ z ∈ collar L s r,
    ∀ t : ℝ, ∀ ht : 0 ≤ t,
      (∀ y, p y - z ∈ box (3*r) → magnet g y S t ≤ level β r) →
      (reach (ghost g S ht) 1 (some x) none (target p z r)).toReal * level β r ^ 2 ≤
        K * (row g P x z (3*r) / (box (3*r)).card) * level β r

omit [DecidableEq V] in
theorem row_nonneg (z : Site) (r : ℕ) : 0 ≤ row g P x z r :=
  Finset.sum_nonneg fun _ _ => response_nonneg ..

variable {g p P x S β H K L s} {r D : ℕ} {z : Site}

theorem Arm.local_bound (h : Arm g p S β H s) (hL : 10 ≤ L)
    (hs : s ≤ 2*(L+4)*r) (hz : z ∈ collar L s r) (hl : H * level β s ≤ level β r)
    {t : ℝ} (ht : 0 ≤ t) (y : V) (hy : p y - z ∈ box (3*r)) :
    magnet g y S t ≤ level β r := by
  obtain ⟨_,hu,hv⟩ := Finset.mem_filter.mp hz
  have hw := mem_box_norm.mp hy
  have hs' : (s : ℝ) ≤ 2*(L+4 : ℝ)*r := by exact_mod_cast hs
  have hl' : (10 : ℝ) ≤ L := by exact_mod_cast hL
  push_cast at hw
  refine (magnet_le_fixed _ _ _ ht).trans ((h y ?_ ?_).trans hl)
  · have hn := norm_le_norm_sub_add z (p y)
    rw [norm_sub_rev] at hn
    linarith only [hn,hw,hv,hs',mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg (α:=ℝ) r)]
  · linarith only [hu,hw,norm_le_norm_sub_add (p y) z]

omit [DecidableEq V] in
theorem row_shift (hz : z ∈ collar L s r) (hd : 3*s ≤ D) :
    row g P x z (3*r) ≤ ∑ y ∈ box D, response g 1 x (P y) := by
  obtain ⟨_,hu,_⟩ := Finset.mem_filter.mp hz
  refine Finset.sum_le_sum_of_injOn (fun y => z+y) (fun _ _ _ _ h => add_left_cancel h)
    ?_ (fun _ _ => le_rfl) (fun _ _ _ => response_nonneg ..)
  intro i hi
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
  apply Cut.box_subset hd
  have hw := mem_box_norm.mp hy
  rw [mem_box_norm]
  push_cast at hw ⊢
  exact (norm_add_le _ _).trans ((add_le_add le_rfl hw).trans hu)

theorem Hit.at_level (h : Hit g p P x S β K L s) (hb : β ∈ Set.Ioc 0 betaChi)
    (hr : 1 ≤ r) (hs : (L+4)*r ≤ s) (hz : z ∈ collar L s r)
    {t : ℝ} (ht : 0 ≤ t)
    (hm : ∀ y, p y-z ∈ box (3*r) → magnet g y S t ≤ level β r) :
    (reach (ghost g S ht) 1 (some x) none (target p z r)).toReal *
      (level β r * (box (3*r)).card) ≤ K * row g P x z (3*r) := by
  have hv : 0 < ((box (3*r)).card : ℝ) := by rw [Pressure.box_card]; positivity
  have h' := h _ hr hs _ hz t ht hm
  rw [sq,← mul_assoc] at h'
  have hu := le_of_mul_le_mul_right h' (level_pos hb hr)
  rw [← mul_div_assoc,le_div_iff₀ hv,mul_assoc] at hu
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
