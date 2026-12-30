module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Phase.Color

/-! A finite set of sites only uses a finite number of colors. The
same order determines every restriction to a smaller observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance.Phase

open Finset
open scoped Classical

def depth (V : Finset Site) : ℕ :=
  V.sup fun v => V.sup fun x => univ.sup fun i => (v i - x i).natAbs

def before (p : ℕ) (V : Finset Site) (v z : Site) : Finset Site :=
  V.filter fun x => address p (z+x) < address p (z+v)

theorem depth_le {V : Finset Site} {v x : Site} (hv : v ∈ V) (hx : x ∈ V) (i : Fin 3) :
    (v i - x i).natAbs ≤ depth V := by
  unfold depth
  exact le_trans (le_sup (f := fun j => (v j - x j).natAbs) (mem_univ i))
    (le_trans (le_sup (f := fun y => univ.sup fun j => (v j - y j).natAbs) hx)
      (le_sup (f := fun w => V.sup fun y => univ.sup fun j => (w j - y j).natAbs) hv))

private theorem comparison {p n : ℕ} {x y z w : Site}
    (hb : ∀ k, (y k - x k).natAbs < period p n + 1)
    (h : residue (period p n) z = residue (period p n) w)
    (hxy : address p (z+x) < address p (z+y)) :
    address p (w+x) < address p (w+y) := by
  have he (a : Site) (k : ℕ) (hk : k ≤ n) :
      color p k (z+a) = color p k (w+a) := by
    rw [color_eq,residue_add,residue_add,restrict_residue hk h]
  change ∃ i, (∀ j, j < i → color p j (z+x) = color p j (z+y)) ∧
    color p i (z+x) < color p i (z+y) at hxy
  obtain ⟨i,hi,hi'⟩ := hxy
  have hle : i ≤ n := by
    by_contra! hlt
    have heq := separated p n (z+x) (z+y)
      (fun k => by simpa only [Pi.add_apply,add_sub_add_left_eq_sub] using hb k) (hi n hlt)
    exact hi'.ne (congrArg (color p i) heq)
  change ∃ i, (∀ j, j < i → color p j (w+x) = color p j (w+y)) ∧
    color p i (w+x) < color p i (w+y)
  refine ⟨i,fun j hj => ?_,?_⟩
  · rw [← he x j (hj.le.trans hle),← he y j (hj.le.trans hle),hi j hj]
  · rwa [← he x i hle,← he y i hle]

theorem reads (p : ℕ) {V : Finset Site} {v : Site} (hv : v ∈ V) (f : Finset Site → ℝ) :
    Reads (period p (depth V)) (fun z => f (before p V v z)) := by
  intro z w h
  refine congrArg f ?_
  apply filter_congr
  intro x hx
  have hb := fun k => (depth_le hv hx k).trans_lt (period_gt p (depth V))
  exact ⟨comparison hb h,comparison hb h.symm⟩

theorem before_inter (p : ℕ) {W V : Finset Site} (hw : W ⊆ V) (v z : Site) :
    before p V v z ∩ W = before p W v z := by
  ext x
  simp only [before,mem_inter,mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hw h.1,h.2⟩,h.1⟩⟩

theorem before_add (p : ℕ) (V : Finset Site) (v z w : Site) :
    before p (V.map (Equiv.addLeft z).toEmbedding) (z+v) w =
      (before p V v (w+z)).map (Equiv.addLeft z).toEmbedding := by
  ext x
  have he (a : Site) : (Equiv.addLeft z).toEmbedding a = z+a := rfl
  simp only [before,mem_filter,mem_map,he]
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,hb⟩
    exact ⟨a,⟨ha,by simpa only [add_assoc] using hb⟩,rfl⟩
  · rintro ⟨a,⟨ha,hb⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,by simpa only [add_assoc] using hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance.Phase
end
