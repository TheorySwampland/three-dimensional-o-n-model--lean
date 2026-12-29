module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Hole.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Root.Region

/-! The actual reverse power through a missing subtree admits a
conditional upper table supported outside the translated physical ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole

open Critical Reference MeasureTheory StatisticalMechanics Meet.Reading Meet.Reading.Orbit Finset
open Meet.Restart.Layer (translate translate_step translate_add translate_zero translate_expand)
open Recovery.Layer.Band.Tree (extent)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Letter.Packet.Field
open Letter.Packet.Field.Hole (pull adjoint_table pull_lpNorm)
open Equator.Rigid (normalizedLaw)
open Planar.Recovery.Strong.Magnetic (info)
open scoped Classical ENNReal RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m n : ℕ}

private theorem move_power (v : Model Q Δ m A) (u : Site) (s : ℕ) (f : Hilbert v.q) :
    translate v.homogeneous u ((step v.fixed ^ s) f) =
      (step v.fixed ^ s) (translate v.homogeneous ((width m)^s • u) f) := by
  induction s generalizing u with
  | zero => simp
  | succ s ih =>
    rw [pow_succ',mul_apply_eq_comp,
      mul_apply_eq_comp,← translate_step v.fixed v.homogeneous,
      ih,pow_succ,mul_smul]

def realSegment (v : Model Q Δ m A) (x : Site) : ℕ → Hilbert v.q → Hilbert v.q
  | 0 => id
  | s+1 => fun F =>
    step v.fixed (translate v.homogeneous (digit m s x) (realSegment v x s F))

theorem realSegment_eq (v : Model Q Δ m A) (x : Site) (s : ℕ) (F : Hilbert v.q) :
    realSegment v x s F = (step v.fixed ^ s) (translate v.homogeneous (residue m s x) F) := by
  induction s with
  | zero =>
    simp only [realSegment,id_eq,pow_zero,residue,ancestor_zero,one_nsmul,sub_self,
      Meet.Restart.Layer.translate_zero,one_apply_eq_self,ContinuousLinearMap.id_apply]
  | succ s ih =>
    simp only [realSegment]
    rw [ih,move_power,pow_succ',mul_apply_eq_comp,
      residue_succ,add_comm (residue m s x),Meet.Restart.Layer.translate_add,ContinuousLinearMap.comp_apply]

private theorem moved_value (v : Model Q Δ m A) (f : (↥(box n) → A) → ℝ) (z : Site)
    (ω : Field 2) :
    Low.value v.W (move z (box n)) (fun y => f (y ∘ moveIndex z (box n))) ω =
      mean v.W n f (Annulus.move (embed z) ω) := by
  let e := moveIndex z (box n)
  unfold Low.value Letter.Packet.Field.mean
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl A)) _ _ fun x => ?_
  change f (x ∘ e) * _ = f (x ∘ e) * _
  apply congrArg (f (x ∘ e) * ·)
  symm
  refine Fintype.prod_equiv e _ _ fun j => ?_
  change (v.W.law (ω.comp ((Reference.translate z).comp (Reference.translate j.val)))).mass (x (e j)) =
    (v.W.law (ω.comp (Reference.translate (z+j.val)))).mass (x (e j))
  rw [Reference.translate_add]

private theorem exterior_value_at (v : Model Q Δ m A) (z : Site) {D : ℝ} (hD : 0 ≤ D)
    {S : Finset Site} (hs : ∀ y ∈ S, D < ‖y-z‖) (f : (↥S → A) → ℝ) :
    Measurable[info (Annulus.beyond (embed z) (D/2))] (Low.value v.W S f) ∧
      ∃ B : ℝ, ∀ ω, |Low.value v.W S f ω| ≤ B := by
  constructor
  · let _ : MeasurableSpace (Field 2) := info (Annulus.beyond (embed z) (D/2))
    refine measurable_sum _ fun x _ => measurable_const.mul ?_
    refine measurable_prod _ fun j _ => Annulus.reader_beyond v.actual.inside j.val ?_ (x j)
    rw [← map_sub,embed_norm]
    have hd := hs j.val j.property
    have hunit : 1 ≤ ‖j.val-z‖ := by
      by_contra! hh
      have hz : ‖j.val-z‖ ≤ (0:ℝ) := by
        simpa only [Nat.cast_zero] using Block.norm_discrete (m := 0)
          (by simpa only [Nat.cast_zero,zero_add] using hh)
      linarith only [hd,hz,hD]
    linarith only [hd,hunit,v.actual.narrow]
  · refine ⟨∑ x, |f x|,fun ω => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)⟩
    rw [abs_mul,abs_of_nonneg (Image.weight_bounds v.W _ x ω).1]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Image.weight_bounds v.W _ x ω).2 (abs_nonneg (f x))

theorem translated_prediction (v : Model Q Δ m A) {s : ℕ} (hs : 1 ≤ s) (z : Site)
    {D : ℝ} (hD : 0 ≤ D) (hn : (n:ℝ) ≤ D)
    (hole : ∃ l < s, ∀ y : Site, ‖y-z‖ ≤ D → digit m l y = 0)
    (f : (↥(box n) → A) → ℝ) {T : Finset Site} (g : (↥T → A) → ℝ) :
    ∃ Z : Field 2 → ℝ,
      Measurable[info (Annulus.beyond (embed z) (D/2))] Z ∧
      (∃ B : ℝ, ∀ ω, |Z ω| ≤ B) ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → lpNorm Z p (normalizedLaw Q).toMeasure ≤
        lpNorm ((Hilbert.tests v.q).expand T g) p v.q.toMeasure) ∧
      ⟪(step v.fixed ^ s) (translate v.homogeneous z ((Hilbert.tests v.q).expand (box n) f)),
        (Hilbert.tests v.q).expand T g⟫ =
        ∫ ω, mean v.W n f (Annulus.move (embed z) ω) * Z ω ∂(normalizedLaw Q).toMeasure := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  obtain ⟨l,hl,hole⟩ := hole
  obtain ⟨J,hJ,hread,he⟩ := compressed_digits v.interior t
  have hj := stationary_tree v.fixed v.interior hJ he
  have hc : ∀ y ∈ J.support T, D < ‖y-z‖ := by
    intro y hy
    by_contra! hb
    have hd := support_digits hread hy hl
    rw [hole y hb] at hd
    exact v.omitted hd
  have hsep : Disjoint (move z (box n)) (J.support T) := by
    refine disjoint_left.mpr fun y hy ht => ?_
    exact (hc y ht).not_ge (((Block.mem_move_box ..).mp hy).trans hn)
  let Z := Low.value v.W (J.support T) (pull J g)
  obtain ⟨hm,hb⟩ := exterior_value_at v z hD hc (pull J g)
  refine ⟨Z,hm,hb,fun p hp hp' => pull_lpNorm J g v.actual.draw hj hp hp',?_⟩
  rw [posterior_tree v.fixed v.interior hJ he hj,real_inner_comm,adjoint_table J hj g,
    real_inner_comm,translate_expand,Plane.separated_table v.actual.draw hsep]
  exact integral_congr_ae (.of_forall fun ω => congrArg (· * Z ω) (moved_value v f z ω))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole
end
