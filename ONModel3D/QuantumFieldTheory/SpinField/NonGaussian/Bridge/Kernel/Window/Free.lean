module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Positive

/-! Reindex the fixed marked window in a large free volume and then
pass the weighted two-visit estimate to the infinite XY state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open scoped Topology

variable {β : ℝ} {Λ : Finset Site}

private theorem restrict {K : Site → Site → ℝ} {i j : ↥Λ}
    (hw : Weighted (fun x y : ↥Λ => K x.val y.val) i j)
    {s : Finset Site} (hs : s ⊆ Λ) (w : Site → ℝ) (hn : ∀ x ∈ s, 0 ≤ w x) :
    (∑ x ∈ s, w x * (K i.val x * K x j.val)) ^ 2 ≤
      4 * K i.val j.val *
       ∑ x ∈ s, ∑ y ∈ s, w x * w y * (K i.val x * K x y * K y j.val) := by
  let e : ↥s ↪ ↥Λ := ⟨fun x => ⟨x.val,hs x.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun x : ↥Λ => x.val) h)⟩
  have h := hw (s.attach.map e) (fun x => w x.val) (by
    intro x hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
    exact hn u.val u.property)
  simp only [Finset.sum_map] at h
  simpa only [← Finset.sum_attach s] using! h

def boxKernel (hβ : 0 ≤ β) (Λ : Finset Site) (y z x : Site) : ℝ :=
  fourPoint (freeLaw β Λ) 0 z x y / freeResponse hβ Λ 0 y

theorem box_weighted (hβ : 0 ≤ β) {y : Site} (h0 : (0 : Site) ∈ Λ) (hy : y ∈ Λ)
    (hp : 0 < freeResponse hβ Λ 0 y) (i j : ↥Λ) :
    Weighted (fun z x : ↥Λ => boxKernel hβ Λ y z.val x.val) i j := by
  let g := freeGraph hβ Λ
  let a : ↥Λ := ⟨0,h0⟩
  let b : ↥Λ := ⟨y,hy⟩
  let P := evaluation a / evaluation b
  have he : freeResponse hβ Λ 0 y = fourier g.charge g.coupling P := by
    rw [freeResponse,dite_eq_left ⟨h0,hy⟩,response_one]
  have heq : (fun z x : ↥Λ => boxKernel hβ Λ y z.val x.val) =
      Switch.background g g.coupling P := by
    funext z x
    have hc : P * evaluation z / evaluation x =
        evaluation a * evaluation z / (evaluation x * evaluation b) := by
      unfold P
      rw [div_mul_eq_mul_div,div_div, mul_comm (evaluation b)]
    rw [boxKernel,Switch.background,hc,he,freeGraph_fourPoint hβ Λ a z x b]
  rw [heq]
  exact finite_weighted g g.nonneg P (hp.trans_eq he) i j

theorem tendsto_boxKernel (hβ : 0 < β) (y z x : Site) :
    Tendsto (fun n => boxKernel hβ.le (box n) y z x) atTop
      (𝓝 (Bridge.background (freeState β) y z x)) := by
  have hd := tendsto_freeResponse hβ.le eventually_subset_box 0 y
  rw [sub_zero] at hd
  exact (tendsto_fourPoint hβ.le eventually_subset_box 0 z x y).div hd
    (Arm.spinTwoPoint_pos hβ y).ne'

theorem free_weighted (hβ : 0 < β) (y i j : Site) :
    Weighted (Bridge.background (freeState β) y) i j := by
  intro s w hw
  have ht := tendsto_boxKernel hβ y
  have hd := tendsto_freeResponse hβ.le eventually_subset_box 0 y
  rw [sub_zero] at hd
  refine le_of_tendsto_of_tendsto
    ((tendsto_finsetSum s fun x _ => ((ht i x).mul (ht x j)).const_mul (w x)).pow 2)
    (((ht i j).const_mul 4).mul (tendsto_finsetSum s fun x _ =>
      tendsto_finsetSum s fun z _ =>
        (((ht i x).mul (ht x z)).mul (ht z j)).const_mul (w x * w z))) ?_
  filter_upwards [eventually_subset_box (insert 0 (insert y (insert i (insert j s)))),
    hd.eventually (lt_mem_nhds (Arm.spinTwoPoint_pos hβ y))] with n hn hp
  have h₀ : (0 : Site) ∈ box n := hn (by simp)
  have hy : y ∈ box n := hn (by simp)
  have hi : i ∈ box n := hn (by simp)
  have hj : j ∈ box n := hn (by simp)
  have hs : s ⊆ box n := fun x hx => hn (by simp [hx])
  exact restrict (K := boxKernel hβ.le (box n) y)
    (box_weighted hβ.le h₀ hy hp ⟨i,hi⟩ ⟨j,hj⟩) hs w hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window
end
