module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Micro
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Means over sets of lattice shifts, carried through one block of
letters. All shifted copies stay copies of one input, which is replaced
by its prediction from the next wall. The differences and the old
private change form the new private change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open MeasureTheory Reference Finset NonGaussian
open Critical Stress.Fixed
open Meet
open Meet.Reading (Hilbert)
open Recovery.Layer.Band.Tree (combine child child_mem width_combine)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos mem_tile)
open UniqueCFT.Report (Law)
open scoped Classical RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

variable {A : Type} [Fintype A] {U U' : Sensor Ω A} {ν : ProbabilityMeasure Ω} {ℓ s r m : ℕ}

/-- The mean of the shifted copies of one input. -/
def spread (D : Finset Site) (X : Ω → ℝ) (σ : Ω) : ℝ := (D.card:ℝ)⁻¹*∑ v ∈ D, X (θ v σ)

def spreadChange (U : Sensor Ω A) (c : Law A) (ℓ r : ℕ) (D : Finset Site) (X : Ω → ℝ) (σ : Ω)
    (a : A) : ℝ := (D.card:ℝ)⁻¹*∑ v ∈ D, shiftChange U c ℓ r X v σ a

theorem spread_bounded (D : Finset Site) {X : Ω → ℝ} (hX : IsBoundedObservable X) :
    IsBoundedObservable (spread D X) :=
  (bounded_sum D fun v _ => shift_bounded hX v).smul _

theorem spreadChange_bounded (U : Sensor Ω A) (c : Law A) (ℓ r : ℕ) (D : Finset Site) {X : Ω → ℝ}
    (hX : IsBoundedObservable X) (a : A) :
    IsBoundedObservable fun σ => spreadChange U c ℓ r D X σ a :=
  (bounded_sum D fun v _ => shiftChange_bounded U c ℓ r hX v a).smul _

theorem spreadChange_zero (U : Sensor Ω A) (c : Law A) (ℓ r : ℕ) (D : Finset Site) (X : Ω → ℝ)
    (σ : Ω) : ∑ a, spreadChange U c ℓ r D X σ a = 0 := by
  simp only [spreadChange,← mul_sum]
  rw [sum_comm]
  simp only [shiftChange_zero,sum_const_zero,mul_zero]

theorem shift_shift (u v : Site) (σ : Ω) : θ v (θ u σ) = θ (u+v) σ :=
  funext fun x => congrArg σ (add_assoc u v x).symm

/-- All shifts of the next cell which end in the given set of old shifts. -/
def grow (m ℓ : ℕ) (D : Finset Site) : Finset Site :=
  (box m ×ˢ D).image fun p => width ℓ • p.1+p.2

private theorem grow_injective {D : Finset Site} (hD : D ⊆ box ℓ) :
    Set.InjOn (fun p : Site × Site => width ℓ • p.1+p.2) (box m ×ˢ D : Finset (Site × Site)) := by
  rintro ⟨e,v⟩ h ⟨e',v'⟩ h' he
  have hv := hD (mem_product.mp h).2
  have hv' := hD (mem_product.mp h').2
  have h₁ := mem_tile.mp (child_mem ℓ e ⟨v,hv⟩)
  have h₂ := mem_tile.mp (child_mem ℓ e' ⟨v',hv'⟩)
  have he' : child ℓ e ⟨v,hv⟩ = child ℓ e' ⟨v',hv'⟩ := he
  rw [he',h₂] at h₁
  subst h₁
  exact Prod.ext rfl (add_left_cancel he)

theorem grow_card {D : Finset Site} (hD : D ⊆ box ℓ) : (grow m ℓ D).card = width m^3*D.card := by
  rw [grow,card_image_of_injOn (grow_injective hD),card_product,box_card]
  rfl

theorem grow_box {D : Finset Site} (hD : D ⊆ box ℓ) : grow m ℓ D ⊆ box (combine m ℓ) := by
  intro x hx
  obtain ⟨⟨e,v⟩,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨he,hv⟩ := mem_product.mp hp
  refine Recovery.Layer.Band.Tree.index_iff.mp ?_
  have h := mem_tile.mp (child_mem ℓ e ⟨v,hD hv⟩)
  change Stress.Fixed.Construction.Mesh.Root.Block.index 0 ℓ (child ℓ e ⟨v,hD hv⟩) ∈ box m
  rwa [h]

/-- The block sum of a mean of copies is a mean over the larger set. -/
theorem spread_grow {D : Finset Site} (hD : D ⊆ box ℓ) (X : Ω → ℝ) (σ : Ω) :
    ∑ e ∈ box m, spread D X (θ (width ℓ • e) σ) =
      spread (grow m ℓ D) (fun τ => (width m:ℝ)^3*X τ) σ := by
  have hw : (width m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (width_pos m).ne'
  rw [spread,grow_card hD,grow,sum_image (grow_injective hD),sum_product]
  simp only [spread,shift_shift,← mul_sum]
  push_cast
  rw [mul_inv]
  field_simp

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q p : Letters A} {F : Hilbert q}

theorem Reads.wall_spread {X : Ω → ℝ} (hg : IsGibbsState betaChi ν) (hU : Inner U ℓ s)
    (hr : 2*r ≤ s) (hr₀ : 0 < r) (hs : s ≤ ℓ) (c : Law A) (hX : IsBoundedObservable X)
    {D : Finset Site} (hD : D ⊆ box ℓ) :
    Reads U ν (0 : Hilbert q) (fun σ => spread D (fromWall r X) σ-spread D X σ)
      (spreadChange U c ℓ r D X) := by
  have hG := hX.gibbsAverage (box (r-1))
  have h := (Reads.sum (q := q) D (F := fun _ => 0)
    (X := fun v σ => fromWall r X (θ v σ)-X (θ v σ)) (V := shiftChange U c ℓ r X)
    (fun v hv => Reads.wall_one hg hU hr hr₀ hs c hX (hD hv))
    (fun v _ => ⟨(shift_bounded hG v).sub (shift_bounded hX v),
      fun a => shiftChange_bounded U c ℓ r hX v a⟩)).smul (D.card:ℝ)⁻¹
  rw [sum_const_zero,smul_zero] at h
  refine (congrArg (fun Y => Reads U ν (0 : Hilbert q) Y (spreadChange U c ℓ r D X)) ?_).mp h
  funext σ
  simp only [spread,sum_sub_distrib,mul_sub]

/-- One block of letters for any finite family of spread inputs. -/
theorem Reads.advance [Nonempty A] {I : Type} [Fintype I] {K : Channel (width m) A}
    {D : I → Finset Site} {X : I → Ω → ℝ} {V : Ω → A → ℝ} {ℓ' s' r' : ℕ} (hℓ : ℓ' = combine m ℓ)
    (hF : Reads U ν F (fun σ => ∑ i, spread (D i) (X i) σ) V)
    (hX : ∀ i, IsBoundedObservable (X i)) (hV : ∀ a, IsBoundedObservable fun σ => V σ a)
    (hz : ∀ σ, ∑ a, V σ a = 0) (hD : ∀ i, D i ⊆ box ℓ) (hg : IsGibbsState betaChi ν)
    (hc : Mixing.Interior K) (hq : Homogeneous q) (hpos : ∀ S x, 0 < entries q S x)
    (hk : K.push q = p) (hU : Coarse U K U')
    (hT : ∀ v, MeasurePreserving (θ v) ν.toMeasure ν.toMeasure)
    (hT' : ∀ u σ i, U.read (θ (width ℓ • u) σ) i = U.read σ (u+i)) (hU' : Inner U' ℓ' s')
    (hr : 2*r' ≤ s') (hr₀ : 0 < r') (hs : s' ≤ ℓ') (c : Law A)
    (hO : ∀ a, IsBoundedObservable fun σ => outward U K (fun u => θ (width ℓ • u)) V σ a) :
    let Y (i : I) (τ : Ω) := (width m:ℝ)^3*X i τ
    Reads U' ν (Carrier.advance hq hpos hk F)
      (fun σ => ∑ i, spread (grow m ℓ (D i)) (fromWall r' (Y i)) σ)
      (fun σ a => gibbsAverage (box (ℓ'-1))
        (fun τ => outward U K (fun u => θ (width ℓ • u)) V τ a) σ+
          ∑ i, spreadChange U' c ℓ' r' (grow m ℓ (D i)) (Y i) σ a) := by
  intro Y
  have hY (i : I) : IsBoundedObservable (Y i) := (hX i).smul _
  have hS : IsBoundedObservable fun σ => ∑ i, spread (D i) (X i) σ :=
    bounded_sum univ fun i _ => spread_bounded (D i) (hX i)
  obtain ⟨B₁,hB₁⟩ := hS.2
  choose B₂ hB₂ using fun a => (hV a).2
  have hin : Inputs (fun σ => ∑ i, spread (D i) (X i) σ) V (max B₁ (∑ a, |B₂ a|)) :=
    ⟨hS.1,fun a => (hV a).1,fun σ => (hB₁ σ).trans (le_max_left _ _),
      fun σ a => ((hB₂ a σ).trans (le_abs_self _)).trans ((single_le_sum
        (f := fun a => |B₂ a|) (fun _ _ => abs_nonneg _) (mem_univ a)).trans (le_max_right _ _)),hz⟩
  have h₁ := hF.push hin hc hq hpos hk hU (T := fun u => θ (width ℓ • u))
    (fun u => hT _) hT'
  have he : (fun σ => ∑ e ∈ box m, ∑ i, spread (D i) (X i) (θ (width ℓ • e) σ)) =
      fun σ => ∑ i, spread (grow m ℓ (D i)) (Y i) σ := by
    funext σ
    rw [sum_comm]
    exact sum_congr rfl fun i _ => spread_grow (hD i) (X i) σ
  rw [he] at h₁
  have hS' : IsBoundedObservable fun σ => ∑ i, spread (grow m ℓ (D i)) (Y i) σ :=
    bounded_sum univ fun i _ => spread_bounded _ (hY i)
  have hs₀ : 0 < s' := by omega
  have h₂ := h₁.average_change hg hS' hO (hU'.own hs hs₀)
  have hwall (i : I) := Reads.wall_spread (q := p) hg hU' hr hr₀ hs c (hY i)
    (D := grow m ℓ (D i)) (hℓ ▸ grow_box (hD i))
  have hb (i : I) : Bounded (fun σ => spread (grow m ℓ (D i)) (fromWall r' (Y i)) σ-
      spread (grow m ℓ (D i)) (Y i) σ) (spreadChange U' c ℓ' r' (grow m ℓ (D i)) (Y i)) :=
    ⟨(spread_bounded _ ((hY i).gibbsAverage _)).sub (spread_bounded _ (hY i)),
      fun a => spreadChange_bounded U' c ℓ' r' _ (hY i) a⟩
  have h₃ := Reads.sum (q := p) univ (F := fun _ => 0) (fun i _ => hwall i) (fun i _ => hb i)
  rw [sum_const_zero] at h₃
  have h₄ := h₂.change h₃ ⟨hS',fun a => (hO a).gibbsAverage _⟩ (Bounded.sum univ fun i _ => hb i)
  refine (congrArg (fun Z => Reads U' ν (Carrier.advance hq hpos hk F) Z _) ?_).mp h₄
  funext σ
  rw [sum_sub_distrib,add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
