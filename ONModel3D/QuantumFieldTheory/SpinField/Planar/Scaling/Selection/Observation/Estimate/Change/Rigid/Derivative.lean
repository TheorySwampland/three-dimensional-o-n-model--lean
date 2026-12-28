module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Channel

/-! # Compare motion derivatives at the same physical labels -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Posterior
open Mesh.Chain (MeanAbs observedTable Jet Potential)
open Mesh.Chain.Detector (joint)
open Mesh.Root (Trim Nets)
open Response.Probe (Sample Bounds normal unitMixed)
open Equator.Trace.Source.Local
open Stress.Fixed.Construction.Response
open Response.Price (centerTV motionSlots dimension_le card_le_dimension Slot slot_probe slot_bracket)

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {T : Grid.Table I} {U : Grid.Table J} {e : J ↪ I}
    {b : Spacing} {u : Set (Point 2)} {h a B m D R w E G : ℝ} {n ρ : ℕ}
    {η : Fin ρ ↪ I × Fin 2}

open Response.Price (gapTable gapTable_read gapTable_pair gapTable_triple)

def changes (T : Grid.Table I) (ν : Grid.Law) (U : Grid.Table J) (e : J ↪ I)
    (p : Probe.Sample I) : Chain.Table J :=
  gapTable (observedTable T ν p) (observedTable U ν (Trim.restrict e p)) e

private theorem Design.slot_sum (ht : Design T ν b u η h a B m D R w E G)
    {α : Type} [Fintype α] {k : ℕ} (hk : k ≤ 3) (hk' : Fintype.card α = 6 ^ k)
    (c : α → ℝ) (f : Probe.Sample I → α → ℝ)
    (hc : ∀ i, |c i| ≤ motionSlots R ^ k)
    (hf : ∀ i, MeanAbs (joint ν I).toMeasure
      (fun p => f p i * Report.mark T η m p) (2 * channelPrice h a B m ρ D E)) :
    MeanAbs (joint ν I).toMeasure
      (fun p => (∑ i, c i * f p i) * Report.mark T η m p)
      (axisPrice h a B m ρ D R E) := by
  have hs := MeanAbs.sum (u := fun p i => c i * (f p i * Report.mark T η m p))
    (fun i => (hf i).mul (hc i))
  refine (hs.congr (G := fun p => (∑ i, c i * f p i) * Report.mark T η m p)
    (fun _ => by simp only [Finset.sum_mul, mul_assoc])).mono ?_
  rw [hk', Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow]
  exact ht.cost_le hk

variable {K : Type} {A : Probe.Sample I → Chain.Table K} {x : K → Point 2}
    {X Y Z : Chain.Motion}

theorem Design.read (ht : Design T ν b u η h a B m D R w E G)
    (hx : ∀ j, ‖x j‖ ≤ R) (ha : ∀ p, (A p).pos = x)
    (i : K) (hX : Slot R X)
    (hf : ∀ d, MeanAbs (joint ν I).toMeasure
      (fun p => (A p).one i d * Report.mark T η m p) (2 * channelPrice h a B m ρ D E)) :
    MeanAbs (joint ν I).toMeasure
      (fun p => (A p).read i X * Report.mark T η m p) (axisPrice h a B m ρ D R E) := by
  have hs := ht.slot_sum (by decide : 1 ≤ 3) (α := Axis) (by norm_num [Axis])
    (fun d => Chain.value (Chain.globalProbe (x i) d) X) (fun p d => (A p).one i d)
    (fun d => (hX (hx i) d).trans_eq (pow_one _).symm) hf
  refine hs.congr ?_
  intro p
  simp only [Chain.Table.read, Chain.Table.test, ha]

theorem Design.pairAt (ht : Design T ν b u η h a B m D R w E G)
    (hx : ∀ j, ‖x j‖ ≤ R) (ha : ∀ p, (A p).pos = x)
    (i j : K) (hX : Slot R X) (hY : Slot R Y)
    (hf : ∀ d f, MeanAbs (joint ν I).toMeasure
      (fun p => (A p).pair i j d f * Report.mark T η m p) (2 * channelPrice h a B m ρ D E)) :
    MeanAbs (joint ν I).toMeasure
      (fun p => (A p).pairAt i j X Y * Report.mark T η m p) (axisPrice h a B m ρ D R E) := by
  have hs := ht.slot_sum (by decide : 2 ≤ 3) (α := Axis × Axis) (by norm_num [Axis])
    (fun d => Chain.value (Chain.globalProbe (x i) d.1) X *
      Chain.value (Chain.globalProbe (x j) d.2) Y) (fun p d => (A p).pair i j d.1 d.2)
    (fun d => by
      rw [abs_mul, sq]
      exact mul_le_mul (hX (hx i) _) (hY (hx j) _) (abs_nonneg _) (zero_le_one.trans ht.slots))
    (fun d => hf d.1 d.2)
  refine hs.congr ?_
  intro p
  rw [Fintype.sum_prod_type]
  simp only [Chain.Table.pairAt, Chain.Table.test, ha]

theorem Design.tripleAt (ht : Design T ν b u η h a B m D R w E G)
    (hx : ∀ j, ‖x j‖ ≤ R) (ha : ∀ p, (A p).pos = x)
    (i j k : K) (hX : Slot R X) (hY : Slot R Y) (hZ : Slot R Z)
    (hf : ∀ d f g, MeanAbs (joint ν I).toMeasure
      (fun p => (A p).triple i j k d f g * Report.mark T η m p)
      (2 * channelPrice h a B m ρ D E)) :
    MeanAbs (joint ν I).toMeasure
      (fun p => (A p).tripleAt i j k X Y Z * Report.mark T η m p)
      (axisPrice h a B m ρ D R E) := by
  have hs := ht.slot_sum (le_refl 3) (α := Axis × Axis × Axis) (by norm_num [Axis])
    (fun d => Chain.value (Chain.globalProbe (x i) d.1) X *
      Chain.value (Chain.globalProbe (x j) d.2.1) Y *
      Chain.value (Chain.globalProbe (x k) d.2.2) Z)
    (fun p d => (A p).triple i j k d.1 d.2.1 d.2.2)
    (fun d => by
      rw [abs_mul, abs_mul, pow_succ, sq]
      have hp := zero_le_one.trans ht.slots
      exact mul_le_mul (mul_le_mul (hX (hx i) _) (hY (hx j) _) (abs_nonneg _) hp)
        (hZ (hx k) _) (abs_nonneg _) (mul_nonneg hp hp))
    (fun d => hf d.1 d.2.1 d.2.2)
  refine hs.congr ?_
  intro p
  rw [Fintype.sum_prod_type]
  simp only [Chain.Table.tripleAt, Chain.Table.test, ha]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _

theorem Design.read_gap (ht : Design T ν b u η h a B m D R w E G)
    (hc : Crop T U e ν b h w E) (hX : Slot R X) :
    MeanAbs (joint ν I).toMeasure (fun p =>
      ((observedTable T ν p).read (e U.root) X -
        (observedTable U ν (Trim.restrict e p)).read U.root X) * Report.mark T η m p)
      (axisPrice h a B m ρ D R E) := by
  have hh : ‖U.pos U.root - U.pos U.root‖ ≤ w := by simpa using ht.width.le
  have hs := ht.read (A := changes T ν U e) (x := T.pos ∘ e)
    (fun i => ht.positions (e i)) (fun _ => rfl) U.root hX
    (fun d => (ht.channel_one hc U.root hh d).mono
      (le_mul_of_one_le_left ht.channel_nonneg one_le_two))
  refine hs.congr ?_
  intro p
  rw [changes, gapTable_read _ _ e (fun i => hc.pos i)]

theorem Design.pair_gap (ht : Design T ν b u η h a B m D R w E G)
    (hc : Crop T U e ν b h w E) (hj : T.pos (e U.root) ∈ u)
    (i j : J) (hr : i = U.root ∨ j = U.root) (hX : Slot R X) (hY : Slot R Y) :
    MeanAbs (joint ν I).toMeasure (fun p =>
      ((observedTable T ν p).pairAt (e i) (e j) X Y -
        (observedTable U ν (Trim.restrict e p)).pairAt i j X Y) * Report.mark T η m p)
      (axisPrice h a B m ρ D R E) := by
  have hl : ∃ l : Fin 2, ![i,j] l = U.root := by
    rcases hr with hr | hr
    · exact ⟨0,hr⟩
    · exact ⟨1,hr⟩
  obtain ⟨l, hl⟩ := hl
  have hs := ht.pairAt (A := changes T ν U e) (x := T.pos ∘ e)
    (fun i => ht.positions (e i)) (fun _ => rfl) i j hX hY
    (fun d f => ht.channel_gap hc hj (by decide : 2 ≤ 3) ![i,j] l hl ![d,f])
  refine hs.congr ?_
  intro p
  rw [changes, gapTable_pair _ _ e (fun i => hc.pos i)]

theorem Design.triple_gap (ht : Design T ν b u η h a B m D R w E G)
    (hc : Crop T U e ν b h w E) (hj : T.pos (e U.root) ∈ u)
    (i j k : J) (hr : j = U.root ∨ k = U.root)
    (hX : Slot R X) (hY : Slot R Y) (hZ : Slot R Z) :
    MeanAbs (joint ν I).toMeasure (fun p =>
      ((observedTable T ν p).tripleAt (e i) (e j) (e k) X Y Z -
        (observedTable U ν (Trim.restrict e p)).tripleAt i j k X Y Z) * Report.mark T η m p)
      (axisPrice h a B m ρ D R E) := by
  have hl : ∃ l : Fin 3, ![i,j,k] l = U.root := by
    rcases hr with hr | hr
    · exact ⟨1,hr⟩
    · exact ⟨2,hr⟩
  obtain ⟨l, hl⟩ := hl
  have hs := ht.tripleAt (A := changes T ν U e) (x := T.pos ∘ e)
    (fun i => ht.positions (e i)) (fun _ => rfl) i j k hX hY hZ
    (fun d f g => ht.channel_gap hc hj (le_refl 3) ![i,j,k] l hl ![d,f,g])
  refine hs.congr ?_
  intro p
  rw [changes, gapTable_triple _ _ e (fun i => hc.pos i)]

theorem Design.pair_far (ht : Design T ν b u η h a B m D R w E G)
    (i j : I) (hr : T.pos i ∈ u ∨ T.pos j ∈ u)
    (hf : ¬ Chain.close T w 2 ![i,j]) (hX : Slot R X) (hY : Slot R Y) :
    MeanAbs (joint ν I).toMeasure
      (fun p => (observedTable T ν p).pairAt i j X Y * Report.mark T η m p)
      (axisPrice h a B m ρ D R E) := by
  have hl : ∃ l : Fin 2, T.pos (![i,j] l) ∈ u := by
    rcases hr with hr | hr
    · exact ⟨0,hr⟩
    · exact ⟨1,hr⟩
  obtain ⟨l, hl⟩ := hl
  exact ht.pairAt (A := observedTable T ν) ht.positions (fun _ => rfl) i j hX hY
    (fun d f => (ht.channel_far (by decide : 2 ≤ 3) ![i,j] l hl hf ![d,f]).mono
      (le_mul_of_one_le_left ht.channel_nonneg one_le_two))

theorem Design.triple_far (ht : Design T ν b u η h a B m D R w E G)
    (i j k : I) (hr : T.pos j ∈ u ∨ T.pos k ∈ u)
    (hf : ¬ Chain.close T w 3 ![i,j,k]) (hX : Slot R X) (hY : Slot R Y) (hZ : Slot R Z) :
    MeanAbs (joint ν I).toMeasure
      (fun p => (observedTable T ν p).tripleAt i j k X Y Z * Report.mark T η m p)
      (axisPrice h a B m ρ D R E) := by
  have hl : ∃ l : Fin 3, T.pos (![i,j,k] l) ∈ u := by
    rcases hr with hr | hr
    · exact ⟨1,hr⟩
    · exact ⟨2,hr⟩
  obtain ⟨l, hl⟩ := hl
  exact ht.tripleAt (A := observedTable T ν) ht.positions (fun _ => rfl) i j k hX hY hZ
    (fun d f g => (ht.channel_far (le_refl 3) ![i,j,k] l hl hf ![d,f,g]).mono
      (le_mul_of_one_le_left ht.channel_nonneg one_le_two))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid
end
