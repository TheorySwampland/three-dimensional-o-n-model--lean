module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Tower

/-! Successive block sums enumerate all fine positions in the resulting block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Reference Meet.Reading Meet.Reading.Orbit Finset
open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Restart.Layer (translate)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m : ℕ} {K : Channel (width m) A} {q : ℕ → Letters A}

/-- The successive block-summed posteriors of the moving letter laws. -/
def advanceTower (hq : ∀ i, Homogeneous (q i)) (hpos : ∀ i V x, 0 < entries (q i) V x)
    (F : Hilbert (q 0)) : ∀ t : ℕ, (∀ i < t, K.push (q i) = q (i + 1)) → Hilbert (q t)
  | 0, _ => F
  | t + 1, hs => advance (hq t) (hpos t) (hs t (Nat.lt_succ_self _))
      (advanceTower hq hpos F t (fun i hi => hs i (Nat.lt_succ_of_lt hi)))

theorem tower_translate (hq : ∀ i, Homogeneous (q i)) (hpos : ∀ i V x, 0 < entries (q i) V x)
    (F : Hilbert (q 0)) (t : ℕ) (hs : ∀ i < t, K.push (q i) = q (i + 1)) (u : Site) :
    Spatial.tower hpos (translate (hq 0) (width m ^ t • u) F) t hs =
      translate (hq t) u (Spatial.tower hpos F t hs) := by
  induction t generalizing u with
  | zero => simp only [pow_zero, one_smul, Spatial.tower]
  | succ t ih =>
    let hs' : ∀ i < t, K.push (q i) = q (i + 1) := fun i hi => hs i (Nat.lt_succ_of_lt hi)
    rw [pow_succ, mul_smul]
    simp only [Spatial.tower, ih]
    exact translate_step (hq (t + 1)) (hq t) (hpos t) (hs t (Nat.lt_succ_self t)) u
      (Spatial.tower hpos F t hs')

private theorem tower_sum {I : Type*} (hpos : ∀ i V x, 0 < entries (q i) V x)
    (D : Finset I) (F : I → Hilbert (q 0)) (t : ℕ) (hs : ∀ i < t, K.push (q i) = q (i + 1)) :
    Spatial.tower hpos (∑ i ∈ D, F i) t hs = ∑ i ∈ D, Spatial.tower hpos (F i) t hs := by
  induction t with
  | zero => simp only [Spatial.tower]
  | succ t ih =>
    simp only [Spatial.tower, ih, map_sum]

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
private theorem double_block {p : Letters A} (hp : Homogeneous p) (m r : ℕ) (F : Hilbert p) :
    blockSum hp (Tree.combine m r) F =
      ∑ d : ↥(box m), translate hp (width r • d.val) (blockSum hp r F) := by
  simp only [blockSum_apply, map_sum, ← translate_apply_add]
  rw [← Fintype.sum_prod_type (fun z : ↥(box m) × ↥(box r) =>
    translate hp (width r • z.1.val + z.2.val) F)]
  exact (Fintype.sum_equiv (Tree.grid m r) _ _ (fun _ => rfl)).symm

theorem advanceTower_eq (hq : ∀ i, Homogeneous (q i)) (hpos : ∀ i V x, 0 < entries (q i) V x)
    (F : Hilbert (q 0)) (k : ℕ) (hs : ∀ i < k + 1, K.push (q i) = q (i + 1)) :
    advanceTower hq hpos F (k + 1) hs =
      Spatial.tower hpos (blockSum (hq 0) (Tree.extent m k) F) (k + 1) hs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let hs' : ∀ i < k + 1, K.push (q i) = q (i + 1) := fun i hi => hs i (Nat.lt_succ_of_lt hi)
    let hk := hs (k + 1) (Nat.lt_succ_self _)
    let R := Reverse.posterior (Hilbert.sample (q (k + 1)) (hpos (k + 1))) hk
    change advance (hq (k + 1)) (hpos (k + 1)) hk (advanceTower hq hpos F (k + 1) hs') =
      R (Spatial.tower hpos (blockSum (hq 0) (Tree.extent m (k + 1)) F) (k + 1) hs')
    rw [ih hs', advance_apply]
    apply congrArg R
    rw [blockSum_apply (hq (k + 1)), Tree.extent, double_block]
    calc
      _ = ∑ d : ↥(box m), Spatial.tower hpos
          (translate (hq 0) (width m ^ (k + 1) • d.val) (blockSum (hq 0) (Tree.extent m k) F))
          (k + 1) hs' :=
        sum_congr rfl fun d _ => (tower_translate hq hpos _ _ hs' d.val).symm
      _ = _ := by rw [← tower_sum, Tree.width_extent]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
