module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Spot


/-! Transfer an unmarked dilation to the exterior word, keeping the magnetic weight on the jet. One step is enough to obtain a remote opening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact

open Network Network.Flow MeasureTheory Set Filter
open Flow.Slot (Mass point scale Room)
open Placement (Layout)
open Critical (Spacing)
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {q u v γ : ℝ} {η : Wide} {k : ℕ}
    {S : Set (Point 2)}


open Module
open Selection.Return.Local.Response
open Power (shift)
open Word (Rule Data Charged Recognizes attach leg)
open Mark.Book (Remote)
attribute [local instance] jetGroup jetSpace jetComplete


open Link.Sheet (layer)
open Initial.Window (reduced shrink)
open Placement (place)
open Mark (undo)

variable {n : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)} {D : Data n}
    {P₁ : Probes n F u}
    (h : Room F u η γ) (p' : Full.Chart η P₁ P) (r : Rule F P H D)
    {O : Family} (ho : Exterior F u O)


def out (F : Network.Flow.Frame κ) (k : ℕ) (O : Family) :=
  place (undo (0,scale F k)).1 (undo (0,scale F k)).2 O

theorem out_plain (F : Network.Flow.Frame κ) (k : ℕ) (hp : Plain O) : Plain (out F k O) :=
  Word.plain_place hp _ _

theorem restore (F : Network.Flow.Frame κ) (k : ℕ) (O : Family) :
    place 0 (scale F k) (out F k O) = O := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  exact Initial.Place.act_undo (0,scale F k) (O.2 i)

include ho in
theorem out_remote (hl : (scale F k).val < u) : Remote F (out F k O) :=
  Initial.Place.remote (q := (0,scale F k)) ho.valid (Flow.Slot.scale_lattice F k)
    fun i => (ho.outside i).clear (by rw [norm_zero,zero_add]; exact hl)

include ho in
theorem out_exterior (hl : (scale F k).val < u) : Exterior F u (out F k O) := by
  have hs := out_remote ho hl
  refine ⟨⟨hs.legal,hs.tuned⟩,fun i => ?_⟩
  exact (ho.outside i).move (q := (0,scale F k))
    (by rw [norm_zero,zero_add]
        exact mul_le_of_le_one_left ((scale F k).property.trans hl).le (Flow.Slot.scale_le_one _ _))

include h in
theorem step_small {k : ℕ} (hk : 1 ≤ k) : (scale F k).val < u := by
  refine lt_of_le_of_lt ?_ (Aperture.small_unit h)
  rw [Flow.Slot.scale_val,Flow.Slot.scale_val]
  exact inv_anti₀ (pow_pos F.ratio.property _) (pow_le_pow_right₀ F.ratio_ge hk)

include ho r p' in
theorem layer_read (hl : (scale F k).val < u) (d : Jet ℂ n) (Y : Values n (Mass F u)) :
    pair (P₁ O) (layer h d k Y) = d^k * pair (P₁ (out F k O)) Y := by
  have ht : 0 ≤ u := ((scale F k).property.trans hl).le
  let B := Local.Point.single u F k ht
  have he := Seed.recenter_jet B p' p' r.low h.fit h.upper (O := O)
    (fun w => ho.join h.fit.one _) (out_remote ho hl) Y
  simp_rw [show ∀ x, B.product η h.fit.one h.upper (fun _ => x) = shrink h k x from
    Local.Point.single_eq η h.fit.one h.upper ht h k] at he
  rw [layer,Radial.graded,ContinuousLinearMap.comp_apply,pair_shift]
  exact congrArg (d^k * ·) he

theorem reduced_twice (i j : ℕ) (w : Flow.Slot.Local F u) :
    reduced h i (reduced h j w) = reduced h (i+j) w := by
  apply Subtype.ext
  refine Sigma.ext rfl (heq_of_eq (funext fun l => ?_))
  change ((w.val.2 l).scale (scale F j)).scale (scale F i) =
    (w.val.2 l).scale (scale F (i+j))
  rw [← Word.scale_mul]
  cases w.val.2 l <;> simp only [Item.scale,Sum.map_inl,Sum.map_inr,smul_smul]
  all_goals simp [show (scale F i * scale F j).val =
    (scale F i).val*(scale F j).val from rfl,mul_assoc]

theorem shrink_twice (i j : ℕ) (x : Mass F u) :
    shrink h i (shrink h j x) = shrink h (i+j) x := by
  refine N.ext fun t => ?_
  have hh : Initial.Tested (fun M => N.eval _ (shrink h i (shrink h j M)) t) := by
    obtain ⟨s,hs⟩ := Initial.Window.shrink_tested h i t
    obtain ⟨u,hu⟩ := Initial.Window.shrink_tested h j s
    exact ⟨u,fun M => (hs _).trans (hu M)⟩
  refine congrFun (hh.ext_point η (Initial.Window.shrink_tested h (i+j) t) ?_) x
  intro w
  simp only [Initial.Window.shrink_point,reduced_twice]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact
end
