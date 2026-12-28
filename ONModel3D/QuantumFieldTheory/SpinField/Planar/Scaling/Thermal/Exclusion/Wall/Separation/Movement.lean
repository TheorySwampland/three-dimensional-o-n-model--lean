module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Preparation

/-! Move a conjugate pair as one object off the observed patch.
Reflection controls the initial end of the motion by four ordinary
first predictions. Analytic transport then reaches the original pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory StatisticalMechanics Filter
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Stress.Fixed (IsBoundedObservable prediction prediction_smul)
open Delete.Exterior (Near limits position translated)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {P : ℝ × κ × ι → Pair} {Y : κ → ι → Wall.Observable} {a : κ → ℝ}
  {D : κ × ι → Set Site} {q : Fin 3} {s d C : ℝ}

private theorem remote_control (ht : Current.BoundedTwist) (hd : 0 ≤ d)
    (hn : Tendsto N l atTop) (hs : 0 < s) (hc : 0 < C)
    (ha : Tendsto a m (𝓝 0)) (hp : ∀ᶠ e in m, 0 < a e)
    (hY : ∀ᶠ e in m, Exclusion.Detection.Positive.Window l N (Y e) (a e) d C)
    (hy : Delete.Exterior.Represents l m (translated q N a d Y) d P) :
    ∀ᶠ y : ℝ in atTop, ∃ B > (0:ℝ), ∀ᶠ z in m.curry l,
      ∃ Z : Stress.Fixed.Observable, IsBoundedObservable Z ∧
        DependsOn Z (box ⌊s * N z.2⌋₊ : Set Site) ∧
        (∀ σ, (P (y,z)).Y σ = Z (shift (position q N y z.1 z.2) σ)) ∧
        prediction Z ⌊s * N z.2⌋₊ ≤ B := by
  obtain ⟨B,hB,h⟩ := Exclusion.Detection.Positive.full (l := l) (N := N) ht hd hc
  filter_upwards [eventually_curry_iff.mp hy,eventually_gt_atTop 0] with y hy' hpos
  refine ⟨y^(2*d) * (B / s^d),by positivity,eventually_curry_iff.mpr ?_⟩
  filter_upwards [eventually_curry_iff.mp hy',hp,hY,ha.eventually_le_const
    (by positivity : 0 < s/16)] with e he he' hY' hc'
  filter_upwards [he,h he' (show 16*a e ≤ s by linarith) hn hY'] with i hi hq
  let c := y^(2*d) * (a e)^(-d)
  have hcp : 0 < c := by unfold c; positivity
  refine ⟨c • ⇑(Y e i),(IsBoundedObservable.of_continuous (Y e i).continuous).smul _,
    fun _ _ hs' => congrArg (c * ·) (hq.1 hs'), fun σ => ?_,?_⟩
  · rw [hi]
    change y^(2*d) * ((a e)^(-d) * Y e i (shift (position q N y e i) σ)) = _
    exact (mul_assoc _ _ _).symm
  rw [prediction_smul,abs_of_pos hcp]
  refine (mul_le_mul_of_nonneg_left hq.2 hcp.le).trans_eq ?_
  unfold c
  rw [Real.div_rpow he'.le hs.le, Real.rpow_neg he'.le]
  field_simp

variable {n : Normal}

def Above (m : Filter (κ × ι)) (D : κ × ι → Set Site) (N : ι → ℕ)
    (n : Normal) (s : ℝ) : Prop :=
  ∀ᶠ z in m, (D z).Finite ∧ ∀ x ∈ D z, 32 * s * N z.2 ≤ (n.ht x : ℝ)

/-- Any positive transverse displacement will do. Constants may
depend on the finite distance and the gap, but not on the width. -/
theorem transverse (ht : Current.BoundedTwist) (hd : 0 ≤ d)
    (hn : Tendsto N l atTop) (hs : 0 < s) (hc : 0 < C)
    (ha : Tendsto a m (𝓝 0)) (hp : ∀ᶠ e in m, 0 < a e)
    (hY : ∀ᶠ e in m, Exclusion.Detection.Positive.Window l N (Y e) (a e) d C)
    (hy : Delete.Exterior.Represents l m (translated q N a d Y) d P)
    (hx : Near (limits l m) (fun z => N z.2.2) P d)
    (hu : ∀ z : ℤ, n.ht (Pi.single q z) = 0) :
    ∀ᶠ y : ℝ in atTop, ∀ D : κ × ι → Set Site, Above (m.curry l) D N n s →
      Dominates (m.curry l) D (fun _ => vacuum)
        (fun z => (fieldMeasure (P (y,z))).toMeasure) := by
  obtain ⟨A,hA,hX⟩ := hx
  have hr : Tendsto (fun z : κ × ι => ⌊s * N z.2⌋₊) (m.curry l) atTop :=
    (tendsto_nat_floor_mul_atTop _ hs).comp (show Tendsto (fun z : κ × ι => N z.2)
      (m.curry l) atTop from fun _ h => eventually_curry_iff.mpr (.of_forall fun _ => hn h))
  have hn' : ∀ᶠ z in m.curry l, 1 ≤ N z.2 :=
    eventually_curry_iff.mpr (.of_forall fun _ => hn.eventually (eventually_ge_atTop 1))
  filter_upwards [eventually_curry_iff.mp (hX s hs),remote_control ht hd hn hs hc ha hp hY hy,
    eventually_gt_atTop (16*s+1)] with y hx' hB hy' D hD
  obtain ⟨B,hBp,hB'⟩ := hB
  apply Dominates.of_boxes ht hr (lt_max_of_lt_right hBp : 0 < max (A / s^d) B)
  filter_upwards [hx',hB',hD,hr.eventually (eventually_gt_atTop 0),hn'] with z ha' hb hf hr' hz
  obtain ⟨Z,hZ,hz',he,hZ'⟩ := hb
  let v := position q N y z.1 z.2
  have hm : 16 * (⌊s*N z.2⌋₊:ℝ) < ‖v‖ := by
    have hi := Nat.floor_le (by positivity : 0 ≤ s * N z.2)
    have h₁ := Nat.lt_floor_add_one (y * N z.2)
    have h₂ : (1:ℝ) ≤ N z.2 := by exact_mod_cast hz
    have h₃ := mul_lt_mul_of_pos_right hy' (show 0 < (N z.2:ℝ) by linarith)
    simp only [v,position,Pi.norm_single,Int.norm_natCast]
    linarith only [hi,h₁,h₂,h₃]
  refine separated (n := n) hr' le_rfl (le_of_eq (hu _)) hm hf.1 ?_
    ha'.1 hz' he hZ (ha'.2.trans (le_max_left ..)) (hZ'.trans (le_max_right ..))
  intro x hxd
  have hi := Nat.floor_le (by positivity : 0 ≤ s * N z.2)
  have hb' : 32 * (⌊s * N z.2⌋₊ : ℝ) ≤ n.ht x := by linarith only [hi,hf.2 x hxd]
  exact_mod_cast hb'

theorem translated_patch {μ : ι → Measure Spin} {G : ι → Set Site} {w : ι → Site}
    (h : Dominates l (fun i => (w i + ·) '' G i) (fun _ => vacuum) μ) :
    Dominates l G (fun _ => vacuum) (fun i => (μ i).map (shift (w i))) := by
  intro ε hε
  obtain ⟨δ,hδ,hD⟩ := h ε hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hD] with i hi X hx hd he
  rw [integral_map (continuous_shift _).measurable.aemeasurable hx.1.aestronglyMeasurable]
  have hv : Valid (X ∘ shift (w i)) :=
    ⟨hx.1.comp (continuous_shift _).measurable,fun _ => hx.2 _⟩
  refine hi _ hv (fun _ _ hs => hd fun x h => hs _ ⟨x,h,rfl⟩) ?_
  exact (Stress.Fixed.integral_translate NonGaussian.Threshold.free_at_chi
    (w i) hx.1).trans_lt he

/-- Simultaneous translation of both insertions in the negative
coordinate direction. The observed patch itself stays in place. -/
def moved (N : ι → ℕ) (b : Fin 3) (μ : κ × ι → Measure Spin)
    (u : ℝ) (z : κ × ι) :=
  (μ z).map (shift (position b N u z.1 z.2))

theorem moved_zero (N : ι → ℕ) (b : Fin 3) (μ : κ × ι → Measure Spin) :
    moved N b μ 0 = μ := by
  funext z
  have he : shift (N := 2) (position b N 0 z.1 z.2) = id := by
    funext σ x
    simp [shift,position]
  rw [moved,he,Measure.map_id]

variable {b : Fin 3} {M : ℝ}

private theorem above (hn : Tendsto N l atTop)
    (hd : ∀ᶠ z in m.curry l, (D z).Finite ∧ ∀ x ∈ D z, -M*N z.2 ≤ (x b : ℝ))
    (s : ℝ) :
    ∀ᶠ u : ℝ in atTop, Above (m.curry l)
      (fun z => (position b N u z.1 z.2 + ·) '' D z) N (Normal.axis b) s := by
  have hn' : ∀ᶠ z in m.curry l, 1 ≤ N z.2 :=
    eventually_curry_iff.mpr (.of_forall fun _ => hn.eventually (eventually_ge_atTop 1))
  filter_upwards [eventually_gt_atTop (16*s+M+1)] with u hu
  filter_upwards [hd,hn'] with z hz hnz
  refine ⟨hz.1.image _,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hv : (1:ℝ) ≤ N z.2 := by exact_mod_cast hnz
  have h₁ := mul_lt_mul_of_pos_right hu (show 0 < (N z.2:ℝ) by linarith)
  have h₂ := Nat.lt_floor_add_one (u*N z.2)
  simp only [Normal.axis_ht,Pi.add_apply,position,Pi.single_eq_same]
  push_cast
  linarith only [hv,h₁,h₂,hz.2 x hx]

/-- The local analytic input is needed only for the simultaneous
one-parameter motion of the two points. The transverse direction is
chosen through the hole in the observed remainder. -/
theorem off_patch (ht : Current.BoundedTwist) (hd : 0 ≤ d)
    (hn : Tendsto N l atTop) (hc : 0 < C)
    (ha : Tendsto a m (𝓝 0)) (hp : ∀ᶠ e in m, 0 < a e)
    (hY : ∀ᶠ e in m, Exclusion.Detection.Positive.Window l N (Y e) (a e) d C)
    (hy : Delete.Exterior.Represents l m (translated q N a d Y) d P)
    (hx : Near (limits l m) (fun z => N z.2.2) P d)
    (hb : b ≠ q)
    (hD : ∀ᶠ z in m.curry l, (D z).Finite ∧ ∀ x ∈ D z, -M*N z.2 ≤ (x b : ℝ)) :
    ∀ᶠ y : ℝ in atTop,
      (∀ U : Ultrafilter (κ × ι), (U : Filter _) ≤ m.curry l → ∀ X : κ × ι → Reading,
        (∀ z, Valid (X z)) → (∀ z, DependsOn (X z) (D z)) →
        ∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f (Set.Ici 0) ∧ ∀ u ∈ Set.Ici (0:ℝ),
          Tendsto (fun z => ∫ σ, X z σ
            ∂moved N b (fun w => (fieldMeasure (P (y,w))).toMeasure) u z)
            (U : Filter _) (𝓝 (f u))) →
      Dominates (m.curry l) D (fun _ => vacuum)
        (fun z => (fieldMeasure (P (y,z))).toMeasure) := by
  have hu (z : ℤ) : (Normal.axis b).ht (Pi.single q z) = 0 := by
    simp [Normal.axis_ht,Pi.single_eq_of_ne hb]
  have hn' : Tendsto (fun z : κ × ι => N z.2) (m.curry l) atTop :=
    fun _ h => eventually_curry_iff.mpr (.of_forall fun _ => hn h)
  obtain ⟨u₀,h₀⟩ := eventually_atTop.mp (above hn hD 1)
  obtain ⟨u,hu₀,hu'⟩ := ((eventually_gt_atTop u₀).and (eventually_gt_atTop 0)).exists
  filter_upwards [transverse ht hd hn one_pos hc ha hp hY hy hx hu] with y htr hF
  let μ := fun z => (fieldMeasure (P (y,z))).toMeasure
  have he : ∀ᶠ v in 𝓝 u, Dominates (m.curry l) D (fun _ => vacuum) (moved N b μ v) := by
    filter_upwards [le_mem_nhds hu₀] with v hv
    exact translated_patch (μ := μ) (l := m.curry l) (G := D)
      (w := fun z => position b N v z.1 z.2)
      (htr (fun z => (position b N v z.1 z.2 + ·) '' D z) (h₀ v hv))
  have hg := Dominates.along (V := moved N b μ) (D := D) (μ := fun _ => vacuum)
    hn' isPreconnected_Ici (Ici_mem_nhds hu') (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) he hF
  rw [moved_zero] at hg
  exact hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
