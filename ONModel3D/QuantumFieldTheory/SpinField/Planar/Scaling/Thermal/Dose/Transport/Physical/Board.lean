module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Board.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Cone.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Cone.Match
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Physical.Code
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Sector.Physical
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Balance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Action.Basic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cut

/-! Two separated holes of the physical plane as a conditional product. The cone of
the lattice is the cone of nonnegative functions, and the positive reset of each
hole commutes with the whole algebra of the other hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Loop.Time.Light (Index)
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Light.Plane (nested nested_le origin localNet Hilbert)
open Light.Recover (pullback)
open Planar.Recovery.Plane.Arm
open Planar.Recovery.Plane.Arm.Collar (Joint omitted positive Word pairVector pairVector_mul mark measurable_mark mark_le)
open Planar.Recovery.Plane.Arm.Product (Code cut cut_ae)
open Planar.Recovery.Plane.Arm.Diagonal (net)
open Planar.Recovery.Plane.Arm.Product.Reset (Ringed weighted reset clip clip_bound Table)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Embedding (j)
open Planar.Recovery.Plane.Arm.Product.Physical (Holes)
open Lower.Frame (twoSlots twoSlotsCoords twoSlots_ae)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => Light.Plane.realize hν v₀ τ
local notation "Ω" => origin hν v₀ τ
local notation "N" => localNet hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net P N J

variable {X Y Z Z' X' Y' : Set ℂ}

omit [IsProbabilityMeasure ρ] in
include hS ha hl hn hu r in
/-- The product of two events is a nonnegative vector of the samples. -/
private theorem rectangle_upper {hd : Disjoint X Y} (I : Joint ρ π G a U μ V hd)
    (hrX : Regular ρ ν μ π G a X) (hrY : Regular ρ ν μ π G a Y)
    {x : Hilbert hν v₀ τ} {A B : Set (Code × Code)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hx : ∀ w : Word ρ π G a U I.codes, w.F = mark A → w.H = mark B → P x = I.ι
      (w.value _ (measurableSet_lt measurable_const I.measurable_k))) : x ∈ upper hν hW τ := by
  obtain ⟨w, hF, hH⟩ := Collar.exists_word r hν hS ha hl hn hu hrX hrY I.codes
    (measurable_mark hA) (measurable_mark hB) (mark_le A) (mark_le B)
  have hv := hx w hF hH
  set hs := measurableSet_lt measurable_const I.measurable_k
  have hi : w.act _ hs (w.value _ hs) = w.value _ hs := by
    apply Lp.ext
    filter_upwards [w.act_ae _ hs (w.value _ hs),
      (Collar.pairFun_memLp _ w.measurable_F w.measurable_H w.F_le w.H_le).coeFn_toLp] with y h₁ h₂
    have h₃ : (w.value _ hs) y = Collar.pairFun w.F w.H y := h₂
    rw [h₁, h₃, Collar.pairFun, ← Complex.ofReal_mul, hF, hH]
    congr 1
    unfold mark
    by_cases h : (y.1, y.2 0) ∈ A <;> by_cases h' : (y.1, y.2 1) ∈ B <;> simp [h, h']
  let R := Law.root a X Y hd
  have hR : Low R := fun p y => ⟨Real.sqrt_nonneg _, rfl⟩
  have hc : Commute (Magnetic.op V w.c) (Magnetic.op V w.b) := Diagonal.op_commute V w.c w.b
  obtain ⟨η, hη, e₁⟩ := hR.square V (fun p => (w.c p.1).wave p) fun p => (w.c p.1).abs_wave_le_one p
  obtain ⟨ζ, hζ, e₂⟩ := hη.square V (fun p => (w.b p.1).wave p) fun p => (w.b p.1).abs_wave_le_one p
  change Magnetic.op V w.c (Magnetic.op V w.c (Light.Ultra.vector V R)) = _ at e₁
  change Magnetic.op V w.b (Magnetic.op V w.b (Light.Ultra.vector V η)) = _ at e₂
  refine upper_of_low hν hW τ hζ ?_
  have h₁ : I.ι (w.value _ hs) = Magnetic.op V w.b (Magnetic.op V w.c (I.ι (w.value _ hs))) :=
    (congrArg I.ι hi).symm.trans (I.act w (w.value _ hs))
  have h₂ : I.ι (w.value _ hs) = Magnetic.op V w.b (Magnetic.op V w.c (Light.Ultra.vector V R)) := I.read w
  have h₃ : Magnetic.op V w.c (Magnetic.op V w.b (Magnetic.op V w.c (Light.Ultra.vector V R))) =
      Magnetic.op V w.b (Magnetic.op V w.c (Magnetic.op V w.c (Light.Ultra.vector V R))) :=
    DFunLike.congr_fun hc.eq (Magnetic.op V w.c (Light.Ultra.vector V R))
  exact hv.trans (h₁.trans ((congrArg (fun y => Magnetic.op V w.b (Magnetic.op V w.c y)) h₂).trans
    ((congrArg (Magnetic.op V w.b) h₃).trans ((congrArg (fun y => Magnetic.op V w.b (Magnetic.op V w.b y)) e₁).trans e₂))))

include r hν hS ha hl hn hu hW ht he in
/-- A physical board for a prescribed choice of exterior records. -/
theorem exists_recorded_board (h : Holes ρ ν μ π G a X Y Z Z' X' Y') (C : Collar.Codes μ X Y) :
    ∃ B : Board N D₀ (upper hν hW τ) X Y, B.Recorded Ω J C := by
  obtain ⟨F, rfl⟩ := Product.Physical.exists_realized_for r hν hS ha hl hn hu hW ht he h C
  obtain ⟨e, hι⟩ := Product.Physical.exists_coordinates r hν hS ha hl hn hu hW ht he h F
  have hopen (i : Fin 2) : IsOpen (omitted X Y i) := by
    fin_cases i
    · exact h.second.open_hole
    · exact h.first.open_hole
  have hne (i : Fin 2) : (omitted X Y i).Nonempty := by
    fin_cases i
    · exact h.nonempty_second
    · exact h.nonempty_first
  have hbd (i : Fin 2) : Bornology.IsBounded (omitted X Y i) := by
    fin_cases i
    · exact h.second.bounded_hole
    · exact h.first.bounded_hole
  have hreg (i : Fin 2) : Regular ρ ν μ π G a (omitted X Y i) := by
    fin_cases i
    · exact h.regular_second
    · exact h.regular_first
  have hside (i : Fin 2) := Product.Physical.side_physical r hν hS ha hl hn hu hW ht he F.I e hι i
    (hopen i) (hne i) (hbd i) (hreg i)
  have hmul : e.In D₀ := e.in_of_sides D₀ fun i s hs => (hside i s hs).1
  obtain ⟨_, _, hR, _⟩ := (Product.Reset.factors r hν hS ha hl hn hu hW ht he h.first.open_hole h.first.bounded_hole
    h.second.open_hole h.nonempty_second h.second.bounded_hole h.first.bounded_ring h.first.hole_ring h.first.apart
    h.first.ring_apart h.first.collar h.regular_first h.regular_second h.regular_union h.regular_ring_first).1
  obtain ⟨_, _, hS', _⟩ := (Product.Reset.factors r hν hS ha hl hn hu hW ht he h.second.open_hole h.second.bounded_hole
    h.first.open_hole h.nonempty_first h.first.bounded_hole h.second.bounded_ring h.second.hole_ring h.second.apart
    h.second.ring_apart h.second.collar h.regular_second h.regular_first (_root_.Set.union_comm X Y ▸ h.regular_union)
    h.regular_ring_second).1
  have hA := (Product.Physical.local_reset hν hS ha hl hn hu hW ht he h.first.hole_ring h.second.hole_ring
    h.window_first h.window_second h.open_first h.open_second h.bounded_first h.bounded_second h.inside_first
    h.inside_second h.windows).mem
  have hB := (Product.Physical.local_reset hν hS ha hl hn hu hW ht he h.second.hole_ring h.first.hole_ring
    h.window_second h.window_first h.open_second h.open_first h.bounded_second h.bounded_first h.inside_second
    h.inside_first h.windows.symm).mem
  have hac {X Y Z : _root_.Set ℂ} (k : Ringed X Y Z) : Disjoint (X ∪ Z) Y :=
    _root_.Set.disjoint_union_left.mpr ⟨k.disjoint, k.ring_apart⟩
  have am := Light.Symmetry.ambient hν hS ha hl hn hu hW ht he
  have hXY' : Disjoint X' Y := h.windows.mono subset_closure
    ((_root_.Set.subset_union_left.trans subset_closure).trans (h.inside_second.trans subset_closure))
  have hYX' : Disjoint Y' X := h.windows.symm.mono subset_closure
    ((_root_.Set.subset_union_left.trans subset_closure).trans (h.inside_first.trans subset_closure))
  have hA' := am.localize h.second.open_hole hXY' hA
  have hB' := am.localize h.first.open_hole hYX' hB
  have cR := Law.remote hν hW τ he h.second.open_hole h.second.bounded_hole (clip a X Z Y)
    (clip_bound a X Z Y) (Product.Reset.clip_outside a X Z Y V (hac h.first))
  have cS := Law.remote hν hW τ he h.first.open_hole h.first.bounded_hole (clip a Y Z' X)
    (clip_bound a Y Z' X) (Product.Reset.clip_outside a Y Z' X V (hac h.second))
  let R := pullback P (Law.op V (clip a X Z Y) (clip_bound a X Z Y))
  let S' := pullback P (Law.op V (clip a Y Z' X) (clip_bound a Y Z' X))
  let A := pullback P (Light.Ultra.operator V (reset a X Z h.first.hole_ring))
  let B := pullback P (Light.Ultra.operator V (reset a Y Z' h.second.hole_ring))
  let Q := F.factors.slots F.I.q
  let E := Q.trans e.U
  have hfirst : E.conjStarAlgEquiv F.first = R * A * R := by
    rw [← Product.Physical.weighted_pullback r hν hS ha hl hn hu hW ht he h.first.hole_ring hR]
    refine ContinuousLinearMap.ext fun y => (Planar.Scaling.Equator.Contact.Outer.Multiply.pullback_vector ?_).symm
    have hy := F.first_embed (E.symm y)
    rw [← hι, ← hι] at hy
    change weighted V a X Z Y h.first.hole_ring (P (E (E.symm y))) = P (E (F.first (E.symm y))) at hy
    rwa [LinearIsometryEquiv.apply_symm_apply] at hy
  have hsecond : E.conjStarAlgEquiv F.second = S' * B * S' := by
    rw [← Product.Physical.weighted_pullback r hν hS ha hl hn hu hW ht he h.second.hole_ring hS']
    refine ContinuousLinearMap.ext fun y => (Planar.Scaling.Equator.Contact.Outer.Multiply.pullback_vector ?_).symm
    have hy := F.second_embed (E.symm y)
    rw [← hι, ← hι] at hy
    change weighted V a Y Z' X h.second.hole_ring (P (E (E.symm y))) = P (E (F.second (E.symm y))) at hy
    rwa [LinearIsometryEquiv.apply_symm_apply] at hy
  have hcut (s : _root_.Set (Code × Code × Code)) (hs : MeasurableSet s) :
      E.conjStarAlgEquiv (cut (F.factors.table F.I.q).law s hs) =
        e.U.conjStarAlgEquiv (cut F.I.q.law (twoSlotsCoords ⁻¹' s) (twoSlotsCoords.measurable hs)) :=
    congrArg e.U.conjStarAlgEquiv (slots_cut F.I.q (F.factors.table F.I.q) rfl rfl rfl s hs)
  let recd : Lower.Frame.Record ![X, Y] e := {
    c := F.I.codes.c
    x := F.I.codes.x
    measurable_c := by rw [Lower.Frame.union_pair]; exact F.I.codes.measurable_c
    measurable_x := fun i => by rw [Product.Physical.others_pair]; exact F.I.codes.measurable_x i
    generates_c := by rw [Lower.Frame.union_pair]; exact F.I.codes.generates_c
    generates_x := fun i => by rw [Product.Physical.others_pair]; exact F.I.codes.generates_x i
    base := rfl
    joint := fun i => F.I.codes.chart_slot _ _ i
    marks := fun i s hs => (hside i s hs).2.2 }
  have hmarks (s : _root_.Set (Code × Code × Code)) (hs : MeasurableSet s) :
      Lower.Frame.Marks J {φ | (F.I.codes.c φ, F.I.codes.x 0 φ, F.I.codes.x 1 φ) ∈ s}
        (E.conjStarAlgEquiv (cut (F.factors.table F.I.q).law s hs) Ω) := by
    have sec := Lower.Frame.sector r hν hS ha hl hn hu hW ht he
    rw [hcut]
    exact (recd.restricts sec hmul _ (twoSlotsCoords.measurable hs)).marks sec.vacuum
  refine ⟨{
    T := F.factors.table F.I.q
    E := E
    cone := cone_match (upper_closed hν hW τ) (upper_zero hν hW τ) (fun _ hx _ hy => upper_add hν hW τ hx hy)
      (fun _ hc _ hx => upper_smul hν hW τ hc hx) (fun _ hx _ hy => upper_pair hν hW τ hu hx hy) E
      sides_generate sideA_measurable sideB_measurable fun A hA B hB => ?_
    cuts := fun s hs => by rw [hcut, cut]; exact hmul _ _ _
    first := fun s hs => by rw [hcut]; exact (hside 0 s hs).2.1
    second := fun s hs => by rw [hcut]; exact (hside 1 s hs).2.1
    left := F.first
    right := F.second
    resets_left := F.first_ae
    resets_right := F.second_ae
    left_far := by rw [hfirst]; exact mul_mem (mul_mem cR hA') cR
    right_far := by rw [hsecond]; exact mul_mem (mul_mem cS hB') cS }, ⟨rfl, rfl, rfl, hmarks⟩⟩
  refine rectangle_upper r hν hS ha hl hn hu hW ht F.I h.regular_first h.regular_second hA hB fun w hF hH => ?_
  refine (hι _).trans (congrArg F.I.ι ?_)
  apply Lp.ext
  have hp := Lower.Frame.twoSlotsCoords_preserving F.I.q (F.factors.table F.I.q) rfl rfl rfl
  let x₀ := cut (F.factors.table F.I.q).law _ (sideB_measurable hB) (one _)
  filter_upwards [twoSlots_ae F.I.q (F.factors.table F.I.q) rfl rfl rfl
      (cut (F.factors.table F.I.q).law _ (sideA_measurable hA) x₀),
    hp.quasiMeasurePreserving.ae_eq_comp (cut_ae (F.factors.table F.I.q).law _ (sideA_measurable hA) x₀),
    hp.quasiMeasurePreserving.ae_eq_comp (cut_ae (F.factors.table F.I.q).law _ (sideB_measurable hB) (one _)),
    hp.quasiMeasurePreserving.ae_eq_comp (one_ae (μ := (F.factors.table F.I.q).law)),
    (Collar.pairFun_memLp _ w.measurable_F w.measurable_H w.F_le w.H_le).coeFn_toLp] with y e₁ e₂ e₃ e₄ e₅
  refine e₁.trans (Eq.trans ?_ e₅.symm)
  change (cut (F.factors.table F.I.q).law _ (sideA_measurable hA) x₀) (twoSlotsCoords y) =
    (sideA ⁻¹' A).indicator (⇑x₀) (twoSlotsCoords y) at e₂
  change x₀ (twoSlotsCoords y) = (sideB ⁻¹' B).indicator (⇑(one _)) (twoSlotsCoords y) at e₃
  change (one (F.factors.table F.I.q).law) (twoSlotsCoords y) = 1 at e₄
  change (cut (F.factors.table F.I.q).law _ (sideA_measurable hA) x₀) (twoSlotsCoords y) = _
  rw [e₂, Collar.pairFun, hF, hH]
  unfold mark
  by_cases hz : (y.1, y.2 0) ∈ A <;> by_cases hz' : (y.1, y.2 1) ∈ B
  · rw [_root_.Set.indicator_of_mem (show twoSlotsCoords y ∈ sideA ⁻¹' A from hz), e₃,
      _root_.Set.indicator_of_mem (show twoSlotsCoords y ∈ sideB ⁻¹' B from hz'), e₄]
    simp [hz, hz']
  · rw [_root_.Set.indicator_of_mem (show twoSlotsCoords y ∈ sideA ⁻¹' A from hz), e₃,
      _root_.Set.indicator_of_notMem (show twoSlotsCoords y ∉ sideB ⁻¹' B from hz')]
    simp [hz']
  · rw [_root_.Set.indicator_of_notMem (show twoSlotsCoords y ∉ sideA ⁻¹' A from hz)]
    simp [hz]
  · rw [_root_.Set.indicator_of_notMem (show twoSlotsCoords y ∉ sideA ⁻¹' A from hz)]
    simp [hz]

include r hν hS ha hl hn hu hW ht he in
theorem exists_board (h : Holes ρ ν μ π G a X Y Z Z' X' Y') :
    Nonempty (Board N D₀ (upper hν hW τ) X Y) := by
  obtain ⟨C⟩ := Collar.exists_codes μ X Y
  obtain ⟨B, _⟩ := exists_recorded_board r hν hS ha hl hn hu hW ht he h C
  exact ⟨B⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
