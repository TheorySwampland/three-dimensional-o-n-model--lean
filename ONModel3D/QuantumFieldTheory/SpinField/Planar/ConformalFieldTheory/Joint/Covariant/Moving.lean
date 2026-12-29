module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound

/-!
# The current as a limit of moving pairs

The splitting of a current is uniform on compact sets of distinct points
and in the direction. The center, the direction, the width and the other
points may therefore move while the pair shrinks.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Covariant

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Function Filter
open scoped Topology


variable {Δ Bj Bt : ℝ} {P : Current.Mixed} {Q : ScalarStressKernel 2 (Fin 2)} {G : Mixed}
    {n : ℕ} {ι : Type*} {F : Filter ι}

/-- Expansion of the first current in the coordinate directions. -/
theorem axial_expand (hs : IsSplit Δ Bj Bt P Q G) (l : Fin n → Label) {x : Config 2 (n + 1)}
    (hx : Injective x) (v : Point 2) : G (n + 1) (Fin.cons (axial v) l) x =
      ∑ j : Fin 3, v j * G (n + 1) (Fin.cons (axial (axis j)) l) x := by
  have h := hs.currentLinear (n + 1) (Fin.cons (axial v) l) x hx 0
  simp only [Fin.update_cons_zero] at h
  have he := LinearMap.pi_apply_eq_sum_univ h.mk' v
  refine he.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [smul_eq_mul]
  congr 1
  change G (n + 1) (Fin.cons (axial fun k => if j = k then 1 else 0) l) x = _
  have ha : (fun k : Fin 3 => if j = k then (1 : ℝ) else 0) = axis j := by
    funext k
    simp only [axis, Pi.single_apply, eq_comm]
  rw [ha]

/-- The joint kernel is continuous in the direction and in all points. -/
theorem axial_tendsto (hs : IsSplit Δ Bj Bt P Q G) (l : Fin n → Label) {v : ι → Point 2}
    {v₀ : Point 2} {x : ι → Config 2 (n + 1)} {x₀ : Config 2 (n + 1)}
    (hv : Tendsto v F (𝓝 v₀)) (hxt : Tendsto x F (𝓝 x₀)) (hx : Injective x₀) :
    Tendsto (fun i => G (n + 1) (Fin.cons (axial (v i)) l) (x i)) F
      (𝓝 (G (n + 1) (Fin.cons (axial v₀) l) x₀)) := by
  have ho := Stress.Fixed.Construction.isOpen_injective_config (n + 1)
  rw [axial_expand hs l hx]
  refine Tendsto.congr' (f₁ := fun i => ∑ j : Fin 3,
    v i j * G (n + 1) (Fin.cons (axial (axis j)) l) (x i)) ?_ ?_
  · filter_upwards [hxt.eventually (ho.mem_nhds hx)] with i hi
    exact (axial_expand hs l hi (v i)).symm
  · refine tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp hv j).mul ?_
    exact (((hs.smooth _ _).continuousOn).continuousAt (ho.mem_nhds hx)).tendsto.comp hxt

/-- All data of the magnetic pair may move at the same time. -/
theorem splitPair_moving (hs : IsSplit Δ Bj Bt P Q G) (l : Fin n → Label) {v : ι → Point 2}
    {v₀ : Point 2} {w : ι → ℝ} {x : ι → Config 2 (n + 1)} {x₀ : Config 2 (n + 1)}
    (hu : ∀ᶠ i in F, radius (v i) = 1) (hv : Tendsto v F (𝓝 v₀)) (hw : Tendsto w F (𝓝[>] 0))
    (hxt : Tendsto x F (𝓝 x₀)) (hx : Injective x₀) :
    Tendsto (fun i => splitPair G Δ Bj (w i) (v i) l (x i)) F
      (𝓝 (G (n + 1) (Fin.cons (axial v₀) l) x₀)) := by
  obtain ⟨A, hAx, hi, hA⟩ := LocallyCompactSpace.local_compact_nhds x₀ _
    ((Stress.Fixed.Construction.isOpen_injective_config (n + 1)).mem_nhds hx)
  have hc := axial_tendsto hs l hv hxt hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp := hs.pair n l [] A hA (fun y hy => hi hy) (ε / 2) (half_pos hε)
  filter_upwards [hw.eventually hp, hu, hxt.eventually hAx,
    Metric.tendsto_nhds.mp hc (ε / 2) (half_pos hε)] with i h₁ h₂ h₃ h₄
  have h₅ : dist (splitPair G Δ Bj (w i) (v i) l (x i))
      (G (n + 1) (Fin.cons (axial (v i)) l) (x i)) < ε / 2 := h₁ (v i) h₂ (x i) h₃
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₅ h₄).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Covariant
end
