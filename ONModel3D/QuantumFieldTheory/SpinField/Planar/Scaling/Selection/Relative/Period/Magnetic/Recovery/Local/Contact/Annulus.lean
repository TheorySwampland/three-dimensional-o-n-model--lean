module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Charge


/-! A weighted layer of the local graph integrates the original unshrunk magnetic word over its exact spherical annulus. The proof includes the original magnetic unit and the Jacobian. -/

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

variable {n : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)} {D : Data n}
    {P₀ : Probes n F q} {P₁ : Probes n F u} {d : Jet ℂ n}
    {X : Values n (Mass F q)}
    (a : Aperture F q v u k)
    (h₀ : Room F q η γ) (b₀ : Flow.Slot.Placement F q)
    (h : Room F u η γ) (b : Flow.Slot.Placement F u)
    (p : Full.Chart η P₀ P) (p' : Full.Chart η P₁ P)
    (r : Rule F P H D) (hd : Charged F P D d) (hv : Recognizes P₀ D X)
    {O : Family} (ho : Exterior F u O) (hp : Plain O)

open Link.Sheet (layer)
open Current.Multiple (norm_le_radius)

theorem off_center (y : base F v) (hv : 0 < v) : y.val ≠ 0 := by
  intro he
  have ht := (edge_pos F.ratio.property (half_pos hv) 1).trans
    ((base_ring F hv).lower y.val y.property)
  rw [he,show radius (0 : Point 2) = 0 by simp [radius]] at ht
  exact lt_irrefl _ ht

include ho hp in
theorem separated (hf : Fit F) (hu : 0 < u) (i : Fin 2) {y : Point 2} (hy : ‖y‖ < u)
    (hz : y ≠ 0) :
    ∀ j, ((attach O i F.ends.unit).2 j).center ≠ y := by
  intro j
  change (Fin.append O.2 (leaf ((0,F.ends.unit),i)).2 j).center ≠ _
  cases j using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    exact fun he => (Word.outside_norm ho hu hp hf.one j).not_ge (by rw [he]; exact hy.le)
  | right j =>
    rw [Fin.append_right]
    exact Ne.symm hz

include h b r hd ho hp a in
theorem annular_density (i : Fin 2) (m : ℕ) (hm : 1 ≤ m) (y : base F v) :
    d^m * D.density (attach (out F m O) i F.ends.unit) y.val =
      (scale F m).val^3 • D.density (attach O i F.ends.unit) ((scale F m).val • y.val) := by
  have hh := out_exterior ho (step_small h hm)
  have hh' := out_plain F m hp
  have hx : Initial.Place.Valid F (attach (out F m O) i F.ends.unit) :=
    hh.join h.fit.one (h.centerLeg b i)
  have hi := Mark.plain_interior h.fit hx.1 (hh'.join (fun _ => rfl))
  have hs := (base_ring F (a.positive.trans a.inner)).inside y.property
  have ha := separated hh hh' h.fit (a.positive.trans a.ordered) i
    ((mem_cube.mp hs).trans a.outer) (off_center y (a.positive.trans a.inner))
  have he := r.affine _ hi _ ha 0 (scale F m)
  rw [attach,Word.place_join,restore,Word.place_leg,zero_add] at he
  rw [show D.density (attach (out F m O) i F.ends.unit) y.val = _ from he.symm,mul_smul_comm]
  exact congrArg ((scale F m).val^3 • ·) (hd.density O i m _)

theorem scale_shell_jet {B : ℝ} (hb : 0 < B) (R : ℝ) (m : ℕ) (f : Point 2 → Jet ℂ n) :
    (∫ z in shell B R 0, ((B^m)⁻¹)^3 • f ((B^m)⁻¹ • z)) =
      ∫ z in shell B R m, f z := by
  have hi : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  have ht := inv_pos.mpr (pow_pos hb m)
  rw [integral_smul,Measure.setIntegral_comp_smul_of_pos volume f _ ht,hi,
    scale_shell hb,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ ht.ne'),one_smul]

include p p' r hv ho hp hd b in
theorem annular_read (i : Fin 2) (m : ℕ) (hm : 1 ≤ m) :
    pair (P₁ O) (layer h d m (restored a h₀ b₀ (base_ring F (a.positive.trans a.inner)) i d X)) =
      ∫ z in shell F.ratio.val (v/2) m, D.density (attach O i F.ends.unit) z := by
  have hl := step_small h hm
  obtain ⟨hi,he⟩ := read_restored a h₀ b₀ p p' r hd hv (out_exterior ho hl)
    (out_plain F m hp) (base_ring F (a.positive.trans a.inner)) i
  rw [layer_read h p' r ho hl,he,← scale_shell_jet F.ratio.property]
  let T := Insertion.times (d^m)
  refine Eq.trans (T.integral_comp_comm hi).symm ?_
  refine setIntegral_congr_fun (measurable_annulus _ _) fun z hz => ?_
  have hh := annular_density a h b r hd ho hp i m hm ⟨z,hz⟩
  rw [Flow.Slot.scale_val] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact
end
