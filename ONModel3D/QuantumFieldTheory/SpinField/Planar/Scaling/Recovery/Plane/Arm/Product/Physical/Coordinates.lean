module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Physical.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Physical.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Physical.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Physical.Realized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Coordinates
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Bridge.Weighted

/-! The two weighted resets of the vacuum are strictly positive functions of
the codes. Hence these functions form the entire physical space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Physical

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light (Index)
open Scaling.Equator.Loop.Time.Lower.Frame (twoSlots)
open Scaling.Equator.Plane.Bridge (Config)
open Scaling.Equator.Contact.Outer.Multiply
open Light.Plane (nested nested_le origin localNet Hilbert)
open Hole (Reading)
open Collar (Reads Word Joint)
open Reset (Ringed Table table weighted reset clip clip_bound)
open Diagonal (net)
open Recovery.Plane.Embedding (j)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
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

include r hν hS ha hl hn hu hW ht he in
/-- A prescribed pair of exterior records can be used for both weighted resets. -/
theorem exists_realized_for (h : Holes ρ ν μ π G a X Y Z Z' X' Y') (C : Collar.Codes μ X Y) :
    ∃ F : Realized ρ π G a U μ V h.first h.second, F.I.codes = C := by
  have hv := nested_le U hW
  obtain ⟨I, rfl⟩ := Collar.exists_joint r hν hS ha hl hn hu hW ht he h.first.open_hole h.first.bounded_hole
    h.first.apart h.first.disjoint (.inl (h.first.bounded_hole.union h.second.bounded_hole))
    h.regular_first h.regular_second h.regular_union C
  obtain ⟨s, σ, R, hs, hRm, hR, hσ, hstate⟩ := Reset.share r hν hS ha hl hn hu hW ht he h.first
    h.second.open_hole h.nonempty_second h.second.bounded_hole h.regular_first h.regular_second
    h.regular_union h.regular_ring_first (I.codes.generates_x 0)
  obtain ⟨s', σ', R', hs', hRm', hR', hσ', hstate'⟩ := Reset.share r hν hS ha hl hn hu hW ht he h.second
    h.first.open_hole h.nonempty_first h.first.bounded_hole h.regular_second h.regular_first
    (Set.union_comm X Y ▸ h.regular_union) h.regular_ring_second (I.codes.generates_x 1)
  obtain ⟨T, hT⟩ := (table I.q hRm hRm' hR hR').exists_left
  obtain ⟨T', hT'⟩ := (table I.q hRm hRm' hR hR').exists_right
  have htotal := Collar.words_total r hν hS ha hl hn hu h.regular_first h.regular_second I.codes
    {z | 0 < I.k z} (measurableSet_lt measurable_const I.measurable_k)
  refine ⟨{
    I := I, factors := ⟨R, R', hRm, hRm', hR, hR'⟩
    first := T, second := T', first_ae := hT, second_ae := hT'
    first_embed := Reset.embed_of_words I hRm hRm' hR hR' htotal _ T fun w => ?_
    second_embed := Reset.embed_of_words I hRm hRm' hR hR' htotal _ T' fun w => ?_ }, rfl⟩
  · obtain ⟨w', hF, hH, hact⟩ := Reset.left_word r hν hS ha hl hn hu hv h.first h.second.bounded_hole
      h.regular_union I.codes hs hRm hR hσ hstate w
    refine ⟨w', (congrArg _ (I.read w)).trans (hact.trans (I.read w').symm), Lp.ext ?_⟩
    refine (hT _ _ (Reset.word_flat I hRm hRm' hR hR' w)).trans (EventuallyEq.trans (.of_forall fun z => ?_)
      (Reset.word_flat I hRm hRm' hR hR' w').symm)
    rw [Reset.left_flat, hF, hH]
  · obtain ⟨w', hF, hH, hact⟩ := Reset.right_word r hν hS ha hl hn hu hv h.second h.first.bounded_hole
      h.regular_union I.codes hs' hRm' hR' hσ' hstate' w
    refine ⟨w', (congrArg _ (I.read w)).trans (hact.trans (I.read w').symm), Lp.ext ?_⟩
    refine (hT' _ _ (Reset.word_flat I hRm hRm' hR hR' w)).trans (EventuallyEq.trans (.of_forall fun z => ?_)
      (Reset.word_flat I hRm hRm' hR hR' w').symm)
    rw [Reset.right_flat, hF, hH]

include r hν hS ha hl hn hu hW ht he in
theorem exists_realized (h : Holes ρ ν μ π G a X Y Z Z' X' Y') :
    Nonempty (Realized ρ π G a U μ V h.first h.second) := by
  obtain ⟨C⟩ := Collar.exists_codes μ X Y
  obtain ⟨F, _⟩ := exists_realized_for r hν hS ha hl hn hu hW ht he h C
  exact ⟨F⟩

include r hS ha hl hn he in
/-- The functions of the codes form the whole physical space. -/
theorem physical_of_realized (h : Holes ρ ν μ π G a X Y Z Z' X' Y')
    (F : Realized ρ π G a U μ V h.first h.second) :
    ∀ u, (bridge hν hu hW ht F.I).p ((bridge hν hu hW ht F.I).read u) = (bridge hν hu hW ht F.I).ι u := by
  have hsource := source r hν hS ha hl hn hu hW ht he F.I h.first.open_hole h.nonempty_first h.first.bounded_hole
    h.second.open_hole h.nonempty_second h.second.bounded_hole h.first.apart h.regular_first h.regular_second
    h.regular_union
  have hf := (Reset.factors r hν hS ha hl hn hu hW ht he h.first.open_hole h.first.bounded_hole
    h.second.open_hole h.nonempty_second h.second.bounded_hole h.first.bounded_ring h.first.hole_ring h.first.apart
    h.first.ring_apart h.first.collar h.regular_first h.regular_second h.regular_union h.regular_ring_first).1
  have hf' := (Reset.factors r hν hS ha hl hn hu hW ht he h.second.open_hole h.second.bounded_hole
    h.first.open_hole h.nonempty_first h.first.bounded_hole h.second.bounded_ring h.second.hole_ring h.second.apart
    h.second.ring_apart h.second.collar h.regular_second h.regular_first (Set.union_comm X Y ▸ h.regular_union)
    h.regular_ring_second).1
  obtain ⟨_, _, hr, _⟩ := hf
  obtain ⟨_, _, hs, _⟩ := hf'
  have hloc := local_reset hν hS ha hl hn hu hW ht he h.first.hole_ring h.second.hole_ring h.window_first
    h.window_second h.open_first h.open_second h.bounded_first h.bounded_second h.inside_first h.inside_second h.windows
  have hac {X Y Z : Set ℂ} (k : Ringed X Y Z) : Disjoint (X ∪ Z) Y :=
    Set.disjoint_union_left.mpr ⟨k.disjoint, k.ring_apart⟩
  have hvac : P Ω = F.I.ι (root F.I) := (Light.Plane.realize_origin hν v₀ τ).trans F.I.vacuum.symm
  have ha' := F.first_embed ((F.factors.slots F.I.q).symm (root F.I))
  have hb' := F.second_embed ((F.factors.slots F.I.q).symm (root F.I))
  rw [LinearIsometryEquiv.apply_symm_apply, ← hvac] at ha' hb'
  exact (bridge hν hu hW ht F.I).from_weighted hsource hloc hr hs
    (Reset.reset_outside a Y Z' h.second.hole_ring V _ _ (Reset.clip_outside a X Z Y V (hac h.first)))
    (Reset.reset_outside a X Z h.first.hole_ring V _ _ (Reset.clip_outside a Y Z' X V (hac h.second)))
    (Law.op_commute V _ _ _ _) (Reset.reset_self a X Z h.first.hole_ring V) (Law.op_self V _ _) Ω _ _
    (left_root F.I _ _ _ _ F.first_ae) (right_root F.I _ _ _ _ F.second_ae) ha' hb'

include r hS ha hl hn he in
theorem exists_coordinates (h : Holes ρ ν μ π G a X Y Z Z' X' Y')
    (F : Realized ρ π G a U μ V h.first h.second) :
    ∃ e : Coordinates F.I.q Ω J, ∀ f, P (e.U f) = F.I.ι f := by
  have hsource := source r hν hS ha hl hn hu hW ht he F.I h.first.open_hole h.nonempty_first h.first.bounded_hole
    h.second.open_hole h.nonempty_second h.second.bounded_hole h.first.apart h.regular_first h.regular_second
    h.regular_union
  have hphys := physical_of_realized r hν hS ha hl hn hu hW ht he h F
  refine ⟨(bridge hν hu hW ht F.I).coordinates hsource hphys (root F.I)
    ((Light.Plane.realize_origin hν v₀ τ).trans F.I.vacuum.symm) ?_
    (Collar.support r hν hS ha hl hn hu hW ht he F.I h.regular_first h.regular_second),
    (bridge hν hu hW ht F.I).physical_identify hsource hphys⟩
  filter_upwards [F.I.root_memLp.coeFn_toLp] with z hz
  rw [hz]
  exact ⟨fun hne => (F.I.nonneg z).lt_of_ne fun h₀ => hne (by rw [← h₀, Complex.ofReal_zero]),
    fun hpos => Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Physical
end
