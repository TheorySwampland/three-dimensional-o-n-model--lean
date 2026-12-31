module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Mass

/-! Moving a signed permutation through the old marks transfers
the sign and the permutation to a single exterior detector leg.
The identity extends from points to arbitrary normal inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Reading

open Network Network.Flow Finset
open Recovery.Letter.Restart.Symmetry (Signed)
open Slot (Room Mass Local point readAt)
open Mark (Book Space Keeps Similar gram view sign)
open Mark.Orbit (turn push polarity)
open Initial.Window (shrink reduced)
open QFTInfra.Foundation (Point)

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {o : F.Tables}
    (h : Room F u η γ) (s : Signed (Fin 2))

theorem reduced_turn (n : ℕ) (w : Local F u) :
    reduced h n (turn s w) = turn s (reduced h n w) := by
  refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun i => ?_)))
  have he (t : Item) :
      (Mark.Orbit.changeItem s t).scale (Slot.scale F n) =
        Mark.Orbit.changeItem s (t.scale (Slot.scale F n)) := by cases t <;> rfl
  exact he _

theorem reduced_sign (n : ℕ) (w : Local F u) :
    polarity s (reduced h n w).val = polarity s w.val := by
  unfold polarity
  refine prod_congr rfl fun i _ => ?_
  let t := w.val.2 i
  have he (x : Item) :
      (if (x.scale (Slot.scale F n)).marks = 0 then s.sign (x.scale (Slot.scale F n)).pin.2.2 else 1) =
        if x.marks = 0 then s.sign x.pin.2.2 else 1 := by
    cases x <;> rfl
  exact he t

variable [Fintype κ] {b : Book κ} {L : Space ℝ →ₗ[ℝ] ℝ}
    {D : Module.End ℝ (κ → ℝ)}
    (ht : b.Printed L D F (Network.Flow.value F.cost F.period_pos o η.width))
    (he : F.ends = b.ends) (hd : ∀ y, gram F L (D y) = y)
    (hs : Similar L) (hi : Mark.Orbit.Invariant b ℝ) (hg : ∀ a, Keeps L a)
local notation "x₀" => F.slice o η.width

include ht in
theorem point_view (j : Fin 2) {y : Point 2} (hy : 1 + F.protect < ‖y‖) (w : Local F u) :
    N.eval _ (point η w) (readAt h.fit.one h.upper η (single j y) o x₀) =
      view L (single j y) (b.state L D F w.val) := by
  have hO := single_remote F j hy
  change Slot.pairing h.fit.one h.upper η (single j y) o x₀ (point η w) = _
  rw [Slot.pairing_point,F.put_slice,b.state_eq L D ht (hO.join h.fit h.upper w.property)
    (Slot.tuned_join F hO.tuned w.property.2.1)]
  exact b.socket_read L D h.fit h.upper hO w.property (b.socket_plain L D h.fit hO (fun _ => rfl))

include ht he hd hs hi hg

theorem point_color (j : Fin 2) {y : Point 2} (hy : 1 + F.protect < ‖y‖) (w : Local F u) :
    polarity s⁻¹ w.val * N.eval _ (point η (turn s⁻¹ w))
      (readAt h.fit.one h.upper η (single j y) o x₀) =
    s.sign j * N.eval _ (point η w) (readAt h.fit.one h.upper η (single (s.perm j) y) o x₀) := by
  rw [point_view h ht _ hy,point_view h ht _ hy]
  have hx := Mark.Book.sign_state h.fit w.property he hd hs hi (hg s⁻¹)
  change sign ℝ s⁻¹ (b.state L D F w.val) = polarity s⁻¹ w.val • b.state L D F (Mark.Orbit.permute s⁻¹ w.val) at hx
  change _ * view L _ (b.state L D F (Mark.Orbit.permute s⁻¹ w.val)) = _
  rw [← smul_eq_mul,← map_smul,← hx]
  change L (Mark.word ℝ (leaf ((y,Frame.unit.2),j)) * _) =
    s.sign j * L (Mark.word ℝ (leaf ((y,Frame.unit.2),s.perm j)) * _)
  rw [← hg s,map_mul,Mark.Orbit.cancel,Mark.word_leaf,Mark.word_leaf,Mark.sign_token,
    smul_mul_assoc,map_smul,smul_eq_mul]
  rfl

theorem color (j : Fin 2) {y : Point 2} (hy : 1 + F.protect < ‖y‖)
    (n : ℕ) (M : Mass F u) :
    N.eval _ (shrink h n (push s⁻¹ M)) (readAt h.fit.one h.upper η (single j y) o x₀) =
      s.sign j * N.eval _ (shrink h n M) (readAt h.fit.one h.upper η (single (s.perm j) y) o x₀) := by
  let P := readAt h.fit.one h.upper η (single j y) o x₀
  let Q := readAt h.fit.one h.upper η (single (s.perm j) y) o x₀
  obtain ⟨A,hA⟩ := Window.shrink_tested h n P
  obtain ⟨B,hB⟩ := Window.shrink_tested h n Q
  have hf : Tested (fun X => N.eval _ (shrink h n (push s⁻¹ X)) P) :=
    ⟨Mark.Orbit.pull s⁻¹ A,fun X => hA _⟩
  have hb : Tested (fun X => s.sign j * N.eval _ (shrink h n X) Q) :=
    ⟨s.sign j • B,fun X => by simp only [map_smul,smul_eq_mul,hB]⟩
  refine congrFun (hf.ext_point η hb ?_) M
  intro w
  rw [Mark.Orbit.push_point,map_smul,Window.shrink_point,Window.shrink_point,
    reduced_turn,map_smul,_root_.smul_apply,smul_eq_mul,← reduced_sign h s⁻¹ n w]
  exact point_color h s ht he hd hs hi hg j hy _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Reading
end
