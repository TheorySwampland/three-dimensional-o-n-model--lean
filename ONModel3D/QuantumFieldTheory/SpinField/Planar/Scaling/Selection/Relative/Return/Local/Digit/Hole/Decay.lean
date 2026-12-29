module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Hole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate.Projection
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Exponent
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Observation

/-! Arbitrary high-band decay on a real segment follows from the
physical annular contraction, centered at that segment's actual hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole

open Critical Filter Reference MeasureTheory Meet.Reading Meet.Reading.Orbit Stress
open Letter.Packet.Field Letter.Packet.Field.Plane
open Meet.Restart.Layer (shift_preserves)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Stress.Insertion.Radial (Band UnitRadius)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Planar.Recovery.Strong.Magnetic (info)
open scoped Classical ENNReal RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ B : ℝ} {m n : ℕ}

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
private theorem exterior_empty :
    Reference.exterior A (∅ : Finset Site) = inferInstanceAs (MeasurableSpace (Site → A)) := by
  refine le_antisymm (exterior_finset_le ∅) ?_
  have hm : Measurable[Reference.exterior A (∅ : Finset Site)] (id : (Site → A) → Site → A) := by
    let E := (↑(∅ : Finset Site) : Set Site)ᶜ
    have he : Measurable[Reference.exterior A (∅ : Finset Site)] (E.domRestrict (π := fun _ => A)) :=
      comap_measurable _
    let _ : MeasurableSpace (Site → A) := Reference.exterior A (∅ : Finset Site)
    refine Measurable.of_eval fun i => ?_
    exact (measurable_pi_apply (⟨i,by simp [E]⟩ : E)).comp he
  simpa only [MeasurableSpace.comap_id] using hm.comap_le

private theorem norm_of_finite_tests (v : Model Q Δ m A) (F : Hilbert v.q) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ (T : Finset Site) (g : (↥T → A) → ℝ),
      |⟪F,(Hilbert.tests v.q).expand T g⟫| ≤ C * ‖(Hilbert.tests v.q).expand T g‖) : ‖F‖ ≤ C := by
  let f (k : ℕ) := (source v.fixed).localize (box k) F
  have ht : Tendsto f atTop (𝓝 F) := by
    have he : (condExpL2 ℝ ℝ (exterior_finset_le (A := A) ∅) F : Hilbert v.q) = F :=
      exterior_fixed ∅ (by rw [exterior_empty]; exact (Lp.memLp F).aestronglyMeasurable)
    simpa only [Finset.sdiff_empty,he] using exterior_limit v.fixed ∅ F
  have hf (k : ℕ) : |⟪F,f k⟫| ≤ C * ‖f k‖ := by
    dsimp only [f]
    rw [Sample.localize_apply,Sample.projection]
    exact h _ _
  have hu : Tendsto (fun k => |⟪F,f k⟫|) atTop (𝓝 |⟪F,F⟫|) :=
    (((innerSL ℝ F).continuous.tendsto F).comp ht).abs
  have hs := le_of_tendsto_of_tendsto hu (ht.norm.const_mul C) (.of_forall hf)
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq] at hs
  rcases (norm_nonneg F).eq_or_lt with hz|hz
  · exact hz.symm.le.trans hC
  exact le_of_mul_le_mul_right hs hz

theorem translated_pair_decay (v : Model Q Δ m A) (hB : 0 ≤ B)
    {s : ℕ} (hs : 1 ≤ s) (z : Site) {D : ℝ} (hD : 8*((n:ℝ)+1) ≤ D)
    (hole : ∃ l < s, ∀ y : Site, ‖y-z‖ ≤ D → digit m l y = 0)
    (f : (↥(box n) → A) → ℝ)
    (hf : (v.cylinder f).read v.system ∈ (Band (magneticExtension (normalizedKernel Q)) Δ B)ᗮ)
    {T : Finset Site} (g : (↥T → A) → ℝ) :
    |⟪(step v.fixed ^ s) (Meet.Restart.Layer.translate v.homogeneous z
        ((Hilbert.tests v.q).expand (box n) f)), (Hilbert.tests v.q).expand T g⟫| ≤
      (8*((n:ℝ)+1)/D)^B * ‖(Hilbert.tests v.q).expand (box n) f‖ *
        ‖(Hilbert.tests v.q).expand T g‖ := by
  have hpos : 0 < D := (by positivity : 0 < 8*((n:ℝ)+1)).trans_le hD
  have hn : (n:ℝ) ≤ D := by linarith only [hD,Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨Z,hZ,⟨M,hM⟩,hLp,hpair⟩ := translated_prediction v hs z hpos.le hn hole f g
  let x := embed z
  let R : Spacing := ⟨D/4,show 0 < D/4 from div_pos hpos (by norm_num)⟩
  let t : Spacing := ⟨8*((n:ℝ)+1)/D,show 0 < 8*((n:ℝ)+1)/D by positivity⟩
  have ht : UnitRadius t.val := ⟨t.property,(div_le_one hpos).mpr hD⟩
  have hr : (Model.ball n).val = R.val*t.val := by
    change 2*((n:ℝ)+1) = (D/4)*(8*((n:ℝ)+1)/D)
    field_simp [hpos.ne']
    ring
  let μ := (normalizedLaw Q).toMeasure
  have hZm : MemLp Z 2 μ :=
    MemLp.of_bound (hZ.mono (Recovery.Strong.Magnetic.info_le _) le_rfl).aestronglyMeasurable M
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hM ω))
  let G : Radial.exterior v.system x R :=
    ⟨hZm.toLp Z,Annulus.outer v.system (U := Annulus.beyond x (D/2)) (fun _ hy =>
      lt_of_lt_of_le (by change D/4 < D/2; linarith only [hpos]) hy) hZm hZ⟩
  obtain ⟨P,hP,hread⟩ := Plane.offset v.system (v.cylinder f) x
  have he := Radial.crossed v.system x hr ht.2 P G
  have hi : |⟪P.val,G.val⟫| ≤
      t.val^B * ‖(Hilbert.tests v.q).expand (box n) f‖ * ‖(Hilbert.tests v.q).expand T g‖ := by
    rw [he,hread]
    refine (abs_real_inner_le_norm ..).trans ?_
    apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
    · refine (Multiple.Expansion.orthogonal_decay v.system.geometry.conformal
        v.system.geometry.bounded hB ht hf).trans ?_
      exact mul_le_mul_of_nonneg_left (Low.cylinder_bound f) (Real.rpow_nonneg t.property.le _)
    · refine (Radial.outward_norm v.system x R G).trans ?_
      change ‖hZm.toLp Z‖ ≤ _
      rw [Lp.norm_toLp,toReal_eLpNorm]
      simpa only [← Lp.norm_def,← toReal_eLpNorm] using hLp 2 (by norm_num) (by norm_num)
  rw [hpair]
  have hI := Plane.integral_pair _ _ _ _
    hP hZm.coeFn_toLp
  change (∫ ω, mean v.W n f (Annulus.move x ω) * Z ω ∂μ) = ⟪P.val,G.val⟫ at hI
  rw [hI]
  exact hi

theorem translated_decay (v : Model Q Δ m A) (hB : 0 ≤ B)
    {s : ℕ} (hs : 1 ≤ s) (z : Site) {D : ℝ} (hD : 0 < D)
    (hole : ∃ l < s, ∀ y : Site, ‖y-z‖ ≤ D → digit m l y = 0)
    (f : (↥(box n) → A) → ℝ)
    (hf : (v.cylinder f).read v.system ∈ (Band (magneticExtension (normalizedKernel Q)) Δ B)ᗮ) :
    ‖(step v.fixed ^ s) (Meet.Restart.Layer.translate v.homogeneous z
        ((Hilbert.tests v.q).expand (box n) f))‖ ≤
      (8*((n:ℝ)+1)/D)^B * ‖(Hilbert.tests v.q).expand (box n) f‖ := by
  by_cases h : 8*((n:ℝ)+1) ≤ D
  · exact norm_of_finite_tests v _ (by positivity)
      (fun T g => translated_pair_decay v hB hs z h hole f hf g)
  refine (iterate_norm v.fixed s _).trans ?_
  have he : ‖Meet.Restart.Layer.translate v.homogeneous z ((Hilbert.tests v.q).expand (box n) f)‖ =
      ‖(Hilbert.tests v.q).expand (box n) f‖ :=
    LinearIsometry.norm_map (Lp.compMeasurePreservingₗᵢ ℝ (Reference.shift z)
      (shift_preserves v.homogeneous z)) _
  rw [he]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow
    ((le_div_iff₀ hD).mpr (by simpa only [one_mul] using le_of_not_ge h)) hB)

theorem common_decay (v : Model Q Δ m A) (hB : 0 ≤ B) (k : ℕ) {q : ℕ} (x : Fin q → Site) :
    ∃ a ∈ box (radius m k), ∀ (i : Fin q) (start s : ℕ), start+s ≤ k → 2*q+2 ≤ s →
      ∀ (n : ℕ) (f : (↥(box n) → A) → ℝ),
      (v.cylinder f).read v.system ∈ (Band (magneticExtension (normalizedKernel Q)) Δ B)ᗮ →
      ‖realSegment v (ancestor m start (x i+a)) s ((Hilbert.tests v.q).expand (box n) f)‖ ≤
        (8*((n:ℝ)+1)/clearance m (2*q+2) s)^B * ‖(Hilbert.tests v.q).expand (box n) f‖ := by
  have hm : 1 ≤ m := by
    have hw : 2 < (width m:ℝ) := v.wide
    by_contra! h
    have hz : m = 0 := by omega
    norm_num [hz,width] at hw
  obtain ⟨a,ha,h⟩ := common_segment hm k x
  refine ⟨a,ha,fun i start s hs hL n f hf => ?_⟩
  rw [realSegment_eq]
  exact translated_decay v hB (by omega) _ (clearance_pos ..) (h i start s hs hL).2 f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole
end
