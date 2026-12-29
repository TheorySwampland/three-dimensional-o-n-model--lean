module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Limit.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Finite.Action

/-! The clip and the shrink factor of a controlled reset act on the physical
space as magnetic readings that omit the other hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open Scaling.Equator.Plane.Bridge (Config)
open Light (Index Patch)
open Light.Plane (nested nested_le origin localNet Hilbert)
open Scaling.Equator.Contact.Outer.Multiply
open Hole (Reading)
open Recovery.Plane.Embedding (j j_realize realVector physical)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Diagonal (net)
open Product.Reset.Limit (balance balance_bound balance_near)
open scoped Topology

private theorem ring_eq (a : ℕ → Spacing) {X Z : Set ℂ} (hd : Disjoint X Z) (p : Index) (w : Law.Words p) :
    Finite.v (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits a (X ∪ Z)ᶜ p) w =
      Finite.u (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits_le a Z p) w := by
  have h : ∀ (A : Finset Scaling.Equator.Plane.Bit) (hA : A ⊆ Patch.total p), A = Law.bits a Z p →
      Hole.Assembly.single (Hole.Layer.law p) (Law.bits_le a X p) hA w =
        Hole.Assembly.single (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits_le a Z p) w := by
    rintro A hA rfl
    rfl
  refine h _ _ (Finset.ext fun k => ?_)
  simp only [Finset.mem_sdiff, Finset.mem_union, Law.mem_bits, Set.mem_compl_iff, Set.mem_union]
  constructor
  · rintro ⟨hk, hn⟩
    by_contra hz
    exact hn (by
      by_cases hx : Contact.planePosition (a p.1) k.1 ∈ X
      · exact .inl ⟨hk, hx⟩
      · exact .inr ⟨hk, fun h => h.elim hx fun h => hz ⟨hk, h⟩⟩)
  · rintro ⟨hk, hz⟩
    exact ⟨hk, fun h => h.elim (fun h => Set.disjoint_left.mp hd h.2 hz) fun h => h.2 (.inr hz)⟩

theorem clip_balance (a : ℕ → Spacing) {X Z : Set ℂ} (hd : Disjoint X Z) (Y : Set ℂ) :
    clip a X Z Y = balance a X (X ∪ Z)ᶜ Y := by
  funext p w
  rw [balance, ring_eq a hd]
  rfl

theorem shrink_balance (a : ℕ → Spacing) {X Z : Set ℂ} (hd : Disjoint X Z) (Y : Set ℂ) :
    shrink a X Z Y = balance a X Y (X ∪ Z)ᶜ := by
  funext p w
  rw [balance, ring_eq a hd, add_comm]
  rfl

private theorem v_fixed (a : ℕ → Spacing) {X Y Q : Set ℂ} (hd : Disjoint X Y) (hQ : Y ⊆ Q) (p : Index)
    {x y : Law.Words p} (h : rest (Law.bits a Y p) x = rest (Law.bits a Y p) y) :
    Finite.v (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits a Q p) x =
      Finite.v (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits a Q p) y := by
  refine Hole.Assembly.single_fixed (Hole.Layer.law p) (Law.bits_le a X p) Finset.sdiff_subset ?_ h
  refine Finset.disjoint_union_right.mpr ⟨(Law.bits_disjoint a X Y p hd).symm, ?_⟩
  refine Finset.disjoint_left.mpr fun k hk hk' => (Finset.mem_sdiff.mp hk').2 (Finset.mem_union_right _ ?_)
  exact (Law.mem_bits a Q p k).mpr ⟨((Law.mem_bits a Y p k).mp hk).1, hQ ((Law.mem_bits a Y p k).mp hk).2⟩

theorem balance_outside (V : Ultrafilter Index) (a : ℕ → Spacing) {X Y Q Q' : Set ℂ} (hd : Disjoint X Y)
    (hQ : Y ⊆ Q) (hQ' : Y ⊆ Q') : Law.Outside V a Y (balance a X Q Q') :=
  .of_forall fun p x y h => by rw [balance, balance, v_fixed a hd hQ p h, v_fixed a hd hQ' p h]

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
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

include r hS ha hl hn he in
/-- A bounded magnetic reading of the plane keeps the vacuum physical. -/
theorem reads_range {b : ℕ → Reading} {f : Field 2 → ℝ} {D : Set ℂ} (hb : Collar.Reads ρ π G a U D b f) :
    Magnetic.op V b (P Ω) ∈ Set.range P := by
  have hi : MemLp f 2 μ.toMeasure :=
    MemLp.of_bound (hb.2.1.mono zeroRecord_le le_rfl).aestronglyMeasurable 1
      (.of_forall fun φ => (Real.norm_eq_abs _).trans_le (hb.2.2.1 φ))
  have hx : hi.toLp f ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      (hb.2.1.stronglyMeasurable.aestronglyMeasurable.congr hi.coeFn_toLp.symm)
  refine ⟨J (realVector (hi.toLp f) hx), ?_⟩
  rw [Light.Plane.realize_origin, Magnetic.op, Reading.multiplier_state, j_realize]
  exact (Action.represented_along r hν hS ha hl hn hu v₀ b _
    ((Complex.ofRealCLM.coeFn_compLp' _).trans (hi.coeFn_toLp.fun_comp Complex.ofRealCLM)) hb.2.2.2).symm

include r hS ha hl hn he in
theorem balance_range {X Q Q' : Set ℂ} (hoX : IsOpen X) (hbX : Bornology.IsBounded X)
    (hXQ : Disjoint (closure X) (closure Q)) (hXQ' : Disjoint (closure X) (closure Q'))
    (hZ : Bornology.IsBounded (X ∪ Q) ∨ Bornology.IsBounded (X ∪ Q)ᶜ)
    (hZ' : Bornology.IsBounded (X ∪ Q') ∨ Bornology.IsBounded (X ∪ Q')ᶜ)
    (hrX : Regular ρ ν μ π G a X) (hrZ : Regular ρ ν μ π G a (X ∪ Q))
    (hrZ' : Regular ρ ν μ π G a (X ∪ Q')) :
    Law.op V (balance a X Q Q') (balance_bound a X Q Q') (P Ω) ∈ Set.range P := by
  have hi := Sheet.Exchange.expands_of_strip r hν hS ha hl hn hW ht he
    (fun _ h => Light.Slab.Band.estimate.strip hν hW (ht.mono_left h))
  refine (P).isometry.isClosedEmbedding.isClosed_range.closure_subset
    (Metric.mem_closure_iff.mpr fun δ hδ => ?_)
  obtain ⟨b, f, hb, hn'⟩ := balance_near r hν hS ha hl hn hu ht he hi v₀ hoX hbX hXQ hXQ' hZ hZ'
    hrX hrZ hrZ' (half_pos hδ)
  refine ⟨_, reads_range r hν hS ha hl hn hu hW ht he hb, ?_⟩
  rw [dist_eq_norm, Light.Plane.realize_origin]
  exact hn'.trans_lt (half_lt_self hδ)

/-- The two factors of the reset of X with ring Z, when Y is a second hole. -/
theorem factors {X Y Z : Set ℂ} (hoX : IsOpen X) (hbX : Bornology.IsBounded X)
    (hoY : IsOpen Y) (hneY : Y.Nonempty) (hbY : Bornology.IsBounded Y) (hbZ : Bornology.IsBounded Z)
    (hdZ : Disjoint X Z) (hXY : Disjoint (closure X) (closure Y)) (hZY : Disjoint Z Y)
    (hring : Disjoint (closure X) (closure (X ∪ Z)ᶜ))
    (hrX : Regular ρ ν μ π G a X) (hrY : Regular ρ ν μ π G a Y) (hrXY : Regular ρ ν μ π G a (X ∪ Y))
    (hrZ : Regular ρ ν μ π G a Zᶜ) :
    (∃ b ∈ side ρ π G a U Y, Reduces P D₀ (Law.op V (clip a X Z Y) (clip_bound a X Z Y)) ∧
      ∀ x, Law.op V (clip a X Z Y) (clip_bound a X Z Y) (P x) = Magnetic.op V b (P x)) ∧
    ∃ b ∈ side ρ π G a U Y, Reduces P D₀ (Law.op V (shrink a X Z Y) (shrink_bound a X Z Y)) ∧
      ∀ x, Law.op V (shrink a X Z Y) (shrink_bound a X Z Y) (P x) = Magnetic.op V b (P x) := by
  have hd : Disjoint X Y := hXY.mono subset_closure subset_closure
  have hYQ : Y ⊆ (X ∪ Z)ᶜ := fun y hy h =>
    h.elim (fun h => Set.disjoint_left.mp hd h hy) fun h => Set.disjoint_left.mp hZY h hy
  have hset : X ∪ (X ∪ Z)ᶜ = Zᶜ := by
    ext y
    simp only [Set.mem_union, Set.mem_compl_iff, not_or]
    constructor
    · exact fun h => h.elim (fun h => Set.disjoint_left.mp hdZ h) And.right
    · exact fun h => (em (y ∈ X)).imp_right fun hx => ⟨hx, h⟩
  have hrW : Regular ρ ν μ π G a (X ∪ (X ∪ Z)ᶜ) := hset ▸ hrZ
  have hbW : Bornology.IsBounded (X ∪ (X ∪ Z)ᶜ) ∨ Bornology.IsBounded (X ∪ (X ∪ Z)ᶜ)ᶜ :=
    .inr (by rwa [hset, compl_compl])
  have hbXY : Bornology.IsBounded (X ∪ Y) ∨ Bornology.IsBounded (X ∪ Y)ᶜ := .inl (hbX.union hbY)
  constructor
  · have h := balance_range r hν hS ha hl hn hu hW ht he hoX hbX hring hXY hbW hbXY hrX hrW hrXY
    obtain ⟨b, hb, _, hr, hx⟩ := Diagonal.reduces_of_range r hν hS ha hl hn hu hW ht he hoY hneY hbY hrY
      _ (balance_bound a X (X ∪ Z)ᶜ Y) (balance_outside V a hd hYQ subset_rfl) h
    simp only [clip_balance a hdZ Y]
    exact ⟨b, hb, hr, hx⟩
  · have h := balance_range r hν hS ha hl hn hu hW ht he hoX hbX hXY hring hbXY hbW hrX hrXY hrW
    obtain ⟨b, hb, _, hr, hx⟩ := Diagonal.reduces_of_range r hν hS ha hl hn hu hW ht he hoY hneY hbY hrY
      _ (balance_bound a X Y (X ∪ Z)ᶜ) (balance_outside V a hd subset_rfl hYQ) h
    simp only [shrink_balance a hdZ Y]
    exact ⟨b, hb, hr, hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
end
