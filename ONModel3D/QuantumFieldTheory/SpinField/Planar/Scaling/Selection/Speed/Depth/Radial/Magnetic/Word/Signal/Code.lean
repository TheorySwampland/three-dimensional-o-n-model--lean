module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal.Simple
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! Round relative to one origin for the entire diagram. The origin
is independent of depth and common to every cut, including both ends
of a Gram entry. The finite box is inactive on all relevant atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal

open Critical Network Diagram Cut Magnetic.Word.Geometry
open MeasureTheory Finset
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {s : Shape} {A B : ℝ} {κ : Type} {F : Flow.Frame κ}

abbrev Mark := Site × ℕ × Fin 2

def shift (B : ℝ) (x : Data s) : Point 2 :=
  if h : ∃ u : Atom s, Allowed u then loc B x h.choose else 0

def place (B : ℝ) (x : Data s) (u : Atom s) := loc B x u - shift B x

def limit (a : Spacing) (b : ℝ) : ℕ := ⌈(a.val+9*b)/a.val⌉₊

def clip (N : ℕ) (v : Site) := if v ∈ box N then v else 0

def mark (a : Spacing) (b B : ℝ) (x : Data s) (u : Atom s) : Mark :=
  (clip (limit a b) (Collision.cell a (place B x u)),
   min (limit a b) ⌊unit B x u / a.val⌋₊,color x u)

def code (a : Spacing) (b B : ℝ) (x : Data s) (w : Multiset (Atom s)) : List Mark :=
  w.toList.map (mark a b B x)

theorem place_le (t : F.Tone) (u : Atom (Contact.form t)) (h : Allowed u) :
    radius (place F.ratio.val (scene t) u) ≤ 9*F.period := by
  have he : ∃ v : Atom (Contact.form t), Allowed v := ⟨u,h⟩
  rw [place,shift,dite_eq_left he]
  exact diameter t _ _ h he.choose_spec

theorem bound (a : Spacing) {x : Point 2} {b : ℝ} (h : radius x ≤ 9*b) :
    Collision.cell a x ∈ box (limit a b) := by
  have ht : a.val * ‖Collision.cell a x‖ ≤ ‖Collision.rounded a x‖ := by
    rw [mul_comm,← le_div_iff₀ a.property]
    refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) a.property.le)).mpr fun i => ?_
    rw [le_div_iff₀ a.property,mul_comm,Int.norm_eq_abs]
    have hi := norm_le_pi_norm (Collision.rounded a x) i
    change ‖a.val * ((Collision.cell a x i) : ℝ)‖ ≤ _ at hi
    rwa [norm_mul,Real.norm_of_nonneg a.property.le,Real.norm_eq_abs] at hi
  refine mem_box_norm.mpr (le_trans ?_ (Nat.le_ceil _))
  rw [le_div_iff₀ a.property,mul_comm]
  have he := Collision.rounded_dist a x
  rw [dist_eq_norm] at he
  exact ht.trans ((norm_le_norm_sub_add _ _).trans (add_le_add he
    ((Collision.norm_le_radius _).trans h)))

theorem mark_eq (a : Spacing) (t : F.Tone) (u : Atom (Contact.form t)) (h : Allowed u) :
    mark a F.period F.ratio.val (scene t) u =
      (Collision.cell a (place F.ratio.val (scene t) u),
       ⌊unit F.ratio.val (scene t) u / a.val⌋₊,color (scene t) u) := by
  have hp := unit_pos F.ratio.property (scene t) u
  have hu := (limits t u h).2
  have hd : ⌊unit F.ratio.val (scene t) u / a.val⌋₊ ≤ limit a F.period := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (Nat.floor_le (div_pos hp a.property).le).trans ((div_le_div_of_nonneg_right
      (hu.trans ((le_mul_of_one_le_left F.period_pos.le (by norm_num : (1:ℝ) ≤ 9)).trans
        (le_add_of_nonneg_left a.property.le))) a.property.le).trans (Nat.le_ceil _))
  rw [mark,clip,ite_eq_left (bound a (place_le t u h)),min_eq_right hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal
end
