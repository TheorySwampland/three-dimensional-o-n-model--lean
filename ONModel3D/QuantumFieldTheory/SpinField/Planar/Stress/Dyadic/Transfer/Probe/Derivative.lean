module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Channel

/-! A table on the common labels records the difference of all
posterior derivatives. Its coordinate changes depend only on the
fixed physical positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Mesh Posterior Scaling
open Mesh.Chain (MeanAbs observedTable)
open Mesh.Root (Nets)
open Mesh.Root (Trim)
open Mesh.Chain.Detector (joint)

section Difference

variable {α β : Type} (A : Chain.Table α) (H : Chain.Table β) (e : β ↪ α)

def gapTable : Chain.Table β where
  pos i := A.pos (e i)
  one i a := A.one (e i) a - H.one i a
  pair i j a b := A.pair (e i) (e j) a b - H.pair i j a b
  triple i j k a b c := A.triple (e i) (e j) (e k) a b c - H.triple i j k a b c
  swap i j a b := by rw [A.swap, H.swap]
  exchange i j k a b c := by rw [A.exchange, H.exchange]
  cycle i j k a b c := by rw [A.cycle, H.cycle]

variable (hpos : ∀ i, H.pos i = A.pos (e i))

include hpos

theorem gapTable_read (i : β) (X : Chain.Motion) :
    (gapTable A H e).read i X = A.read (e i) X - H.read i X := by
  simp only [Chain.Table.read, Chain.Table.test, gapTable, hpos, mul_sub, Finset.sum_sub_distrib]

theorem gapTable_pair (i j : β) (X Y : Chain.Motion) :
    (gapTable A H e).pairAt i j X Y = A.pairAt (e i) (e j) X Y - H.pairAt i j X Y := by
  simp only [Chain.Table.pairAt, Chain.Table.test, gapTable, hpos, mul_sub, Finset.sum_sub_distrib]

theorem gapTable_triple (i j k : β) (X Y Z : Chain.Motion) :
    (gapTable A H e).tripleAt i j k X Y Z =
      A.tripleAt (e i) (e j) (e k) X Y Z - H.tripleAt i j k X Y Z := by
  simp only [Chain.Table.tripleAt, Chain.Table.test, gapTable, hpos, mul_sub,
    Finset.sum_sub_distrib]

end Difference

def Slot (R : ℝ) (X : Chain.Motion) : Prop :=
  ∀ {x : Point 2}, ‖x‖ ≤ R → ∀ d, |Chain.value (Chain.globalProbe x d) X| ≤ motionSlots R

theorem slot_probe (R : ℝ) (a : Axis) : Slot R (Chain.probe a) :=
  fun {_} hx d => Probe.value_probe hx d a

theorem slot_bracket (R : ℝ) (a b : Axis) :
    Slot R (Chain.bracket (Chain.probe a) (Chain.probe b)) :=
  fun {_} hx d => Probe.value_bracket hx d a b

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {T : Grid.Table (I ⊕ Fin 2)} {U : Grid.Table J} {e : J ↪ I ⊕ Fin 2}
    {b : Spacing} {u : Test} {h a B m D R C w E G : ℝ} {n : ℕ}

def changes (T : Grid.Table (I ⊕ Fin 2)) (ν : Grid.Law) (U : Grid.Table J) (e : J ↪ I ⊕ Fin 2)
    (p : Probe.Sample (I ⊕ Fin 2)) : Chain.Table J :=
  gapTable (observedTable T ν p) (observedTable U ν (Trim.restrict e p)) e

private theorem Design.slot_sum (ht : Design T ν b u h a B m D R C w E)
    {α : Type} [Fintype α] {k : ℕ} (hk : k ≤ 3) (hk' : Fintype.card α = 6 ^ k)
    (c : α → ℝ) (f : Probe.Sample (I ⊕ Fin 2) → α → ℝ)
    (hc : ∀ i, |c i| ≤ motionSlots R ^ k)
    (hf : ∀ i, MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => f p i * (Probe.product T p - m)) (2 * channelPrice h a B D E)) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => (∑ i, c i * f p i) * (Probe.product T p - m))
      (axisPrice h a B D R E) := by
  have hs := MeanAbs.sum (u := fun p i => c i * (f p i * (Probe.product T p - m)))
    (fun i => (hf i).mul (hc i))
  refine (hs.congr (G := fun p => (∑ i, c i * f p i) * (Probe.product T p - m))
    (fun _ => by simp only [Finset.sum_mul, mul_assoc])).mono ?_
  rw [hk', Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow]
  exact ht.cost_le hk

variable {K : Type} {A : Probe.Sample (I ⊕ Fin 2) → Chain.Table K} {x : K → Point 2}
    {X Y Z : Chain.Motion}

theorem Design.read (ht : Design T ν b u h a B m D R C w E)
    (hx : ∀ j, ‖x j‖ ≤ R) (ha : ∀ p, (A p).pos = x)
    (i : K) (hX : Slot R X)
    (hf : ∀ d, MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => (A p).one i d * (Probe.product T p - m)) (2 * channelPrice h a B D E)) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => (A p).read i X * (Probe.product T p - m)) (axisPrice h a B D R E) := by
  have hs := ht.slot_sum (by decide : 1 ≤ 3) (α := Axis) (by norm_num [Axis])
    (fun d => Chain.value (Chain.globalProbe (x i) d) X) (fun p d => (A p).one i d)
    (fun d => (hX (hx i) d).trans_eq (pow_one _).symm) hf
  refine hs.congr ?_
  intro p
  simp only [Chain.Table.read, Chain.Table.test, ha]

theorem Design.pairAt (ht : Design T ν b u h a B m D R C w E)
    (hx : ∀ j, ‖x j‖ ≤ R) (ha : ∀ p, (A p).pos = x)
    (i j : K) (hX : Slot R X) (hY : Slot R Y)
    (hf : ∀ d f, MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => (A p).pair i j d f * (Probe.product T p - m)) (2 * channelPrice h a B D E)) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => (A p).pairAt i j X Y * (Probe.product T p - m)) (axisPrice h a B D R E) := by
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

theorem Design.tripleAt (ht : Design T ν b u h a B m D R C w E)
    (hx : ∀ j, ‖x j‖ ≤ R) (ha : ∀ p, (A p).pos = x)
    (i j k : K) (hX : Slot R X) (hY : Slot R Y) (hZ : Slot R Z)
    (hf : ∀ d f g, MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => (A p).triple i j k d f g * (Probe.product T p - m))
      (2 * channelPrice h a B D E)) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => (A p).tripleAt i j k X Y Z * (Probe.product T p - m))
      (axisPrice h a B D R E) := by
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

theorem Design.read_gap (ht : Design T ν b u h a B m D R C w E)
    (hc : Crop T U e ν b h w E) (hX : Slot R X) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (fun p =>
      ((observedTable T ν p).read (e U.root) X -
        (observedTable U ν (Trim.restrict e p)).read U.root X) * (Probe.product T p - m))
      (axisPrice h a B D R E) := by
  have hh : ‖U.pos U.root - U.pos U.root‖ ≤ w := by simpa using ht.width.le
  have hs := ht.read (A := changes T ν U e) (x := T.pos ∘ e)
    (fun i => ht.positions (e i)) (fun _ => rfl) U.root hX
    (fun d => (ht.channel_one hc U.root hh d).mono
      (le_mul_of_one_le_left ht.channel_nonneg one_le_two))
  refine hs.congr ?_
  intro p
  rw [changes, gapTable_read _ _ e (fun i => hc.pos i)]

theorem Design.pair_gap (ht : Design T ν b u h a B m D R C w E)
    (hc : Crop T U e ν b h w E) (hj : T.pos (e U.root) ∈ Support.active u)
    (i j : J) (hr : i = U.root ∨ j = U.root) (hX : Slot R X) (hY : Slot R Y) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (fun p =>
      ((observedTable T ν p).pairAt (e i) (e j) X Y -
        (observedTable U ν (Trim.restrict e p)).pairAt i j X Y) * (Probe.product T p - m))
      (axisPrice h a B D R E) := by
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

theorem Design.triple_gap (ht : Design T ν b u h a B m D R C w E)
    (hc : Crop T U e ν b h w E) (hj : T.pos (e U.root) ∈ Support.active u)
    (i j k : J) (hr : j = U.root ∨ k = U.root)
    (hX : Slot R X) (hY : Slot R Y) (hZ : Slot R Z) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (fun p =>
      ((observedTable T ν p).tripleAt (e i) (e j) (e k) X Y Z -
        (observedTable U ν (Trim.restrict e p)).tripleAt i j k X Y Z) * (Probe.product T p - m))
      (axisPrice h a B D R E) := by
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

theorem Design.pair_far (ht : Design T ν b u h a B m D R C w E)
    (i j : I ⊕ Fin 2) (hr : T.pos i ∈ Support.active u ∨ T.pos j ∈ Support.active u)
    (hf : ¬ Chain.close T w 2 ![i,j]) (hX : Slot R X) (hY : Slot R Y) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => (observedTable T ν p).pairAt i j X Y * (Probe.product T p - m))
      (axisPrice h a B D R E) := by
  have hl : ∃ l : Fin 2, T.pos (![i,j] l) ∈ Support.active u := by
    rcases hr with hr | hr
    · exact ⟨0,hr⟩
    · exact ⟨1,hr⟩
  obtain ⟨l, hl⟩ := hl
  exact ht.pairAt (A := observedTable T ν) ht.positions (fun _ => rfl) i j hX hY
    (fun d f => (ht.channel_far (by decide : 2 ≤ 3) ![i,j] l hl hf ![d,f]).mono
      (le_mul_of_one_le_left ht.channel_nonneg one_le_two))

theorem Design.triple_far (ht : Design T ν b u h a B m D R C w E)
    (i j k : I ⊕ Fin 2) (hr : T.pos j ∈ Support.active u ∨ T.pos k ∈ Support.active u)
    (hf : ¬ Chain.close T w 3 ![i,j,k]) (hX : Slot R X) (hY : Slot R Y) (hZ : Slot R Z) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => (observedTable T ν p).tripleAt i j k X Y Z * (Probe.product T p - m))
      (axisPrice h a B D R E) := by
  have hl : ∃ l : Fin 3, T.pos (![i,j,k] l) ∈ Support.active u := by
    rcases hr with hr | hr
    · exact ⟨1,hr⟩
    · exact ⟨2,hr⟩
  obtain ⟨l, hl⟩ := hl
  exact ht.tripleAt (A := observedTable T ν) ht.positions (fun _ => rfl) i j k hX hY hZ
    (fun d f g => (ht.channel_far (le_refl 3) ![i,j,k] l hl hf ![d,f,g]).mono
      (le_mul_of_one_le_left ht.channel_nonneg one_le_two))

theorem Crop.outside (hc : Crop T U e ν b h w E) (hw : 0 < w)
    {i : I ⊕ Fin 2} (hi : i ∉ Set.range e) :
    w < Critical.Interaction.radius (T.pos i - T.pos (e U.root)) := by
  by_contra! h
  exact hi (hc.trim.covers i (h.trans (by linarith)))

theorem Crop.long (hc : Crop T U e ν b h w E) (hw : 0 < w)
    {i : I ⊕ Fin 2} (hi : i ∉ Set.range e) (j k : J) (hr : j = U.root ∨ k = U.root) :
    ¬ Chain.close T w 3 ![i,e j,e k] := by
  intro h
  refine not_le.mpr (hc.outside hw hi) ?_
  rcases hr with rfl | rfl
  · exact h 0 1
  · exact h 0 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price
end
