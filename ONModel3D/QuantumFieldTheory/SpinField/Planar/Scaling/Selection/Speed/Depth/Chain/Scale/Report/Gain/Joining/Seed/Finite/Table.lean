module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Average.Limit

/-! Finite trials can be nonstationary. The left marginal bound uses the actual
small-word law at each center, while the right one uses the whole record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Seed

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (positive project fiber Hilbert)
open Recovery.Letter (Word)
open Meet.Restart
open Reflect (windowField)
open Reflect.Trial (Admissible payment)
open Real (exp log)
open scoped Classical Topology

open Reflect (partialField)
open Reflect.Trial (payment_mono payment_scale payment_sum)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p : Letters A} {L M m n R N r k : ℕ} {c d D κ η : ℝ}
    {t : Tariff} {F : LocalArray A} {v : Site}

abbrev Table (A : Type) := Site → ∀ r, Word A r → ℝ

def Eligible (q : Table A) (v : Site) (m r n : ℕ) (B : ℝ)
    (ξ : Word A R → Word A R → ℝ) : Prop :=
  (∀ x z, 0 ≤ ξ x z) ∧
  (∀ x z, ξ x z ≠ 0 → ∀ j ∉ box r, Carrier.extend x j = Carrier.extend z j) ∧
  (∀ z, ∑ x, ξ x z ≤ B * q v R z) ∧
  (∀ i ∈ box n, ∀ y : Word A m,
    ∑ x with Reflect.slice i m x = y, ∑ z, ξ x z ≤ B * q (v+i) m y)

def charge (q : Table A) (F : LocalArray A) (v : Site) (L n : ℕ)
    (ξ : Word A R → Word A R → ℝ) : ℝ :=
  payment ξ (fun x z => max 0
    (area F v L n x - area F v L n z - log (q v R x / q v R z)))

variable {ι : Type*} {l : Filter ι} {q : ι → Table A} {Y : ι → LocalArray A}

def Arrives (l : Filter ι) (q : ι → Table A) (p : Letters A) : Prop :=
  ∀ v r x, Tendsto (fun i => q i v r x) l (𝓝 (entries p (box r) x))

omit [MeasurableSingletonClass A] [Nonempty A] in
theorem Arrives.slack (hq : Arrives l q p) (hp : ∀ S x, 0 < entries p S x)
    {B B' : ℝ} (hb : B < B') (w : Site) (r : ℕ) :
    ∀ᶠ i in l, ∀ x, B*entries p (box r) x ≤ B'*q i w r x :=
  eventually_all.mpr fun x => (((hq w r x).const_mul B').eventually_const_lt
    (mul_lt_mul_of_pos_right hb (hp _ _))).mono fun _ h => h.le

omit [MeasurableSingletonClass A] in
theorem Arrives.eligible (hq : Arrives l q p) (hp : ∀ S x, 0 < entries p S x)
    {B B' : ℝ} (hb : B < B') {ξ : Word A R → Word A R → ℝ}
    (he : Reflect.Trial.Admissible p m r n B ξ) (v : Site) :
    ∀ᶠ i in l, Eligible (q i) v m r n B' ξ := by
  have hs : ∀ᶠ i in l, ∀ u : ↥(box n), ∀ x, B*entries p (box m) x ≤ B'*q i (v+u.val) m x :=
    eventually_all.mpr fun u => hq.slack hp hb _ _
  filter_upwards [hq.slack hp hb v R,hs] with i h₁ h₂
  exact ⟨he.nonneg,he.outer,fun z => (he.column z).trans (h₁ z),
    fun u hu y => (he.row u hu y).trans (h₂ ⟨u,hu⟩ y)⟩

omit [MeasurableSingletonClass A] in
theorem Arrives.bill [l.NeBot] (hq : Arrives l q p) (hp : ∀ S x, 0 < entries p S x)
    (hy : ∀ v r x, Tendsto (fun i => Y i v r x) l (𝓝 (F v r x)))
    (h : ∀ᶠ i in l, ∀ B : ℝ, 1 ≤ B → ∀ ξ : Word A (8*R) → Word A (8*R) → ℝ,
      Eligible (q i) v (M*L^4) (2*R) (3*R+2*L) B ξ →
      charge (q i) (Y i) v L (3*R+2*L) ξ ≤ B*η) :
    Bill p F v M L R η := by
  intro B hB ξ he
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] B) (𝓝 B) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto (ht.mul_const η)
  filter_upwards [self_mem_nhdsWithin] with t hBt
  change B < t at hBt
  refine le_of_tendsto (f := fun i => charge (q i) (Y i) v L (3*R+2*L) ξ) ?_
    ((h.and (hq.eligible hp hBt he v)).mono fun _ hi => hi.1 t (hB.trans hBt.le) ξ hi.2)
  · refine tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun z _ => ?_
    have ha := (hq v (8*R) x).div (hq v (8*R) z) (hp _ _).ne'
    have hl := (Real.continuousAt_log (div_pos (hp _ x) (hp _ z)).ne').tendsto.comp ha
    exact tendsto_const_nhds.mul (tendsto_const_nhds.max
      (((area_limit hy v L _ x).sub (area_limit hy v L _ z)).sub hl))

end Seed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
