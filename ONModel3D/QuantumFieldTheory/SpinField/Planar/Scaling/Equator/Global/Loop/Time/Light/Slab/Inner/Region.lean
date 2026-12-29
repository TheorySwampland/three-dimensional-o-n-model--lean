module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Region.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Site

/-! # Distinct events at a common time cut have separated periodic regions -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner.Family

open UniqueCFT.Entropy
open scoped Classical

private theorem bit (i : ZMod 2) : i = 0 ∨ i = 1 := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i

private theorem int_eq_of_cast_eq {m : ℕ} {x y : ℤ}
    (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) (he : (x : ZMod m) = (y : ZMod m)) : x = y := by
  have hm := (ZMod.intCast_eq_intCast_iff' x y m).mp he
  rwa [Int.emod_eq_of_lt hx.1 hx.2, Int.emod_eq_of_lt hy.1 hy.2] at hm

private theorem cell_coordinate {m R : ℕ} (hr : 0 < R) {i j : ZMod 2} {x y : ℤ}
    (hx : (m:ℤ)*i.val+30*R ≤ x ∧ x ≤ (m:ℤ)*((i.val:ℤ)+1)-30*R)
    (hy : (m:ℤ)*j.val+30*R ≤ y ∧ y ≤ (m:ℤ)*((j.val:ℤ)+1)-30*R)
    (he : (x : ZMod (2*m)) = (y : ZMod (2*m))) : x = y ∧ i = j := by
  have hbound (s : ZMod 2) (u : ℤ)
      (hu : (m:ℤ)*s.val+30*R ≤ u ∧ u ≤ (m:ℤ)*((s.val:ℤ)+1)-30*R) :
      0 ≤ u ∧ u < (2*m:ℕ) := by
    rcases bit s with hs | hs <;> simp [hs, ZMod.val_one] at hu <;> omega
  have heq := int_eq_of_cast_eq (hbound i x hx) (hbound j y hy) he
  refine ⟨heq, ?_⟩
  rcases bit i with hi | hi <;> rcases bit j with hj | hj <;>
    simp [hi, hj, ZMod.val_one] at hx hy ⊢ <;> omega

variable {n : ℕ} {F : Family n} {T d : ℕ+} {h D E q₁ q₂ R : ℕ} {τ : ℤ}

theorem Fits.events_x_interval (hf : F.Fits T d h D E R τ) (g : Geometry T d h D E q₁ q₂ R)
    (u : Chess.Slot → ℤ) (v w : ℤ) (hv : |v| ≤ R) (i : Chess.Slot) (z : Sweep.Site)
    (hz : z ∈ (F.events h u v w i).probe.region) :
    (d.val:ℤ)*i.2.1.val+30*R ≤ (F.events h u v w i).pose.atSite z 0 ∧
      (F.events h u v w i).pose.atSite z 0 ≤ (d.val:ℤ)*((i.2.1.val:ℤ)+1)-30*R := by
  have hm := g.x_margin
  rw [events_region] at hz
  have hfit := hf.event_across u i z (by rwa [event_region])
  have ha : |2*((F.event h i (u i)).pose.atSite z 0-(d.val:ℤ)*i.2.1.val)-(d.val:ℤ)| ≤
      (D:ℤ)-32*R := by omega
  obtain ⟨hlo,hhi⟩ := abs_le.mp ha
  have hv' := abs_le.mp hv
  rw [events_x, mul_add, mul_one]
  split <;> omega

theorem Fits.events_y_interval (hf : F.Fits T d h D E R τ) (g : Geometry T d h D E q₁ q₂ R)
    (hr : 2 ≤ R) (u : Chess.Slot → ℤ) (v w : ℤ) (hw : |w| ≤ R) (i : Chess.Slot) (z : Sweep.Site)
    (hz : z ∈ (F.events h u v w i).probe.region) :
    (h+1:ℤ)*i.1.val+30*R ≤ (F.events h u v w i).pose.atSite z 1 ∧
      (F.events h u v w i).pose.atSite z 1 ≤ (h+1:ℤ)*((i.1.val:ℤ)+1)-30*R := by
  have hm := g.y_margin
  rw [events_region] at hz
  have hfit := hf.event_height hr u i z (by rwa [event_region])
  have ha : |2*(F.event h i (u i)).pose.atSite z 1 -
      (if i.1 = 0 then (h+1:ℤ) else 3*(h+1:ℤ))| ≤ (E:ℤ)-30*R := by omega
  obtain ⟨hlo,hhi⟩ := abs_le.mp ha
  have hw' := abs_le.mp hw
  rw [events_y]
  rcases bit i.1 with hi | hi <;>
    simp [hi, ZMod.val_one] at hlo hhi ⊢ <;> omega

/-- The two time windows remain disjoint modulo the full time period. -/
theorem events_time_slot (g : Geometry T d h D E q₁ q₂ R)
    (u : Chess.Slot → ℤ) (v w : ℤ)
    (ht : ∀ i, |(F.events h u v w i).time-(τ+((T.val/2:ℕ):ℤ)*i.2.2.val)| ≤ 2*(R:ℤ))
    {i j : Chess.Slot}
    (he : ((F.events h u v w i).time : ZMod T.val) = ((F.events h u v w j).time : ZMod T.val)) :
    i.2.2 = j.2.2 := by
  have hm := g.x_margin
  have hw := g.width_le
  have hd := g.x_room
  have hTmin : 2 ≤ T.val := by have hp := d.pos; omega
  let s (i : Chess.Slot) := (F.events h u v w i).time-τ+2*(R:ℤ)
  have hb (i : Chess.Slot) : 0 ≤ s i ∧ s i < T.val := by
    have hi := abs_le.mp (ht i)
    rcases bit i.2.2 with he | he <;> simp [he, ZMod.val_one] at hi <;> dsimp [s] <;> omega
  have he' : (s i : ZMod T.val) = (s j : ZMod T.val) := by
    simp only [s, Int.cast_add, Int.cast_sub, he]
  have hs := int_eq_of_cast_eq (hb i) (hb j) he'
  have hi := abs_le.mp (ht i)
  have hj := abs_le.mp (ht j)
  dsimp only [s] at hs
  rcases bit i.2.2 with hi' | hi' <;> rcases bit j.2.2 with hj' | hj' <;>
    simp [hi', hj', ZMod.val_one] at hi hj ⊢ <;> omega

/-- The real time difference inside one time window is controlled before
taking the periodic quotient. -/
theorem events_time_diff (u : Chess.Slot → ℤ) (v w : ℤ)
    (ht : ∀ i, |(F.events h u v w i).time-(τ+((T.val/2:ℕ):ℤ)*i.2.2.val)| ≤ 2*(R:ℤ))
    {i j : Chess.Slot} (hs : i.2.2 = j.2.2) :
    |(F.events h u v w i).time-(F.events h u v w j).time| ≤ 4*(R:ℤ) := by
  have hi := abs_le.mp (ht i)
  have hj := abs_le.mp (ht j)
  rw [hs] at hi
  rw [abs_le]
  omega

/-- An event embeds into its periodic section. Different events at the
same periodic time have disjoint neighborhoods in that section. -/
theorem Fits.separated (hf : F.Fits T d h D E R τ) (g : Geometry T d h D E q₁ q₂ R)
    (hr : 2 ≤ R) (u : Chess.Slot → ℤ) (v w : ℤ) (hv : |v| ≤ R) (hw : |w| ≤ R)
    (ht : ∀ i, |(F.events h u v w i).time-(τ+((T.val/2:ℕ):ℤ)*i.2.2.val)| ≤ 2*(R:ℤ)) :
    let A := F.events h u v w
    (∀ i, Set.InjOn ((A i).pose.reduce (2*d) (Chess.period 2 h)) ↑(A i).probe.region) ∧
      ∀ i j, i ≠ j → ((A i).time : ZMod T.val) = ((A j).time : ZMod T.val) →
        Disjoint ((A i).probe.region.image ((A i).pose.reduce (2*d) (Chess.period 2 h)))
          ((A j).probe.region.image ((A j).pose.reduce (2*d) (Chess.period 2 h))) := by
  let A := F.events h u v w
  have ha (i j : Chess.Slot) (z z' : Sweep.Site)
      (hz : z ∈ (A i).probe.region) (hz' : z' ∈ (A j).probe.region)
      (he : (A i).pose.reduce (2*d) (Chess.period 2 h) z = (A j).pose.reduce (2*d) (Chess.period 2 h) z') :
      (A i).pose.atSite z = (A j).pose.atSite z' ∧ i.2.1 = j.2.1 ∧ i.1 = j.1 := by
    rw [Plate.Pose.reduce_apply, Plate.Pose.reduce_apply] at he
    have hx := cell_coordinate (m := d.val) (by omega : 0 < R)
      (hf.events_x_interval g u v w hv i z hz) (hf.events_x_interval g u v w hv j z' hz')
      (congrArg Prod.fst he)
    have hy := cell_coordinate (m := h+1) (by omega : 0 < R)
      (hf.events_y_interval g hr u v w hw i z hz) (hf.events_y_interval g hr u v w hw j z' hz')
      (congrArg Prod.snd he)
    refine ⟨?_, hx.2, hy.2⟩
    funext k
    fin_cases k
    · exact hx.1
    · exact hy.1
  refine ⟨?_, ?_⟩
  · intro i z hz z' hz' he
    exact (A i).pose.atSite_injective (ha i i z z' hz hz' he).1
  · intro i j hij htime
    refine Finset.disjoint_left.mpr fun p hp hp' => ?_
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨z',hz',he⟩ := Finset.mem_image.mp hp'
    have hab := ha i j z z' hz hz' he.symm
    exact hij (Prod.ext hab.2.2 (Prod.ext hab.2.1 (events_time_slot g u v w ht htime)))

/-- Separation is unchanged when the two transverse coordinates are exchanged. -/
theorem Fits.separated_swap (hf : F.Fits T d h D E R τ) (g : Geometry T d h D E q₁ q₂ R)
    (hr : 2 ≤ R) (u : Chess.Slot → ℤ) (v w : ℤ) (hv : |v| ≤ R) (hw : |w| ≤ R)
    (ht : ∀ i, |(F.events h u v w i).time-(τ+((T.val/2:ℕ):ℤ)*i.2.2.val)| ≤ 2*(R:ℤ)) :
    let A := fun i => (F.events h u v w i).swap
    (∀ i, Set.InjOn ((A i).pose.reduce (Chess.period 2 h) (2*d)) ↑(A i).probe.region) ∧
      ∀ i j, i ≠ j → ((A i).time : ZMod T.val) = ((A j).time : ZMod T.val) →
        Disjoint ((A i).probe.region.image ((A i).pose.reduce (Chess.period 2 h) (2*d)))
          ((A j).probe.region.image ((A j).pose.reduce (Chess.period 2 h) (2*d))) := by
  let A := F.events h u v w
  obtain ⟨hin, hsep⟩ := hf.separated g hr u v w hv hw ht
  have hs (i : Chess.Slot) (z : Sweep.Site) :
      ((A i).swap.pose.reduce (Chess.period 2 h) (2*d)) z =
        (((A i).pose.reduce (2*d) (Chess.period 2 h)) z).swap := by
    simp [Plate.Event.swap, Plate.Pose.reduce_apply, Plate.Pose.atSite_swap]
    rfl
  have heq {i j : Chess.Slot} {z z' : Sweep.Site}
      (he : (A i).swap.pose.reduce (Chess.period 2 h) (2*d) z =
        (A j).swap.pose.reduce (Chess.period 2 h) (2*d) z') :
      (A i).pose.reduce (2*d) (Chess.period 2 h) z = (A j).pose.reduce (2*d) (Chess.period 2 h) z' := by
    rw [hs, hs] at he
    exact Prod.swap_injective he
  refine ⟨?_, ?_⟩
  · intro i z hz z' hz' he
    exact hin i hz hz' (heq he)
  · intro i j hij htime
    refine Finset.disjoint_left.mpr fun p hp hp' => ?_
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨z',hz',he⟩ := Finset.mem_image.mp hp'
    exact Finset.disjoint_left.mp (hsep i j hij htime)
      (Finset.mem_image_of_mem _ hz) (Finset.mem_image.mpr ⟨z', hz', heq he⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner.Family
end
