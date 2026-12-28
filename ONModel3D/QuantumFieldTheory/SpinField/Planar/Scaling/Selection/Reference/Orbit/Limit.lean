module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory.Row

/-! Construct limiting multilinear rows while preserving the growth rate in the layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit

open Filter Meet Meet.Trajectory Meet.Green Meet.Resolvent
open scoped Topology

variable {ι H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {k : ℕ}

/-- Directional limits of a bounded degree give a continuous multilinear map. -/
theorem limit_map [l.NeBot] {p : ι → FormalMultilinearSeries ℝ X H}
    (hp : BoundedCoeff l p) (k : ℕ)
    (h : ∀ v, ∃ x, Tendsto (fun s => p s k v) l (𝓝 x)) :
    ∃ q : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) H,
      ∀ v, Tendsto (fun s => p s k v) l (𝓝 (q v)) := by
  choose q hq using h
  let Q : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => X) H := {
    toFun := q
    map_update_add' := fun v i x y => by
      refine tendsto_nhds_unique (hq _) (((hq _).add (hq _)).congr fun s => ?_)
      exact ((p s k).map_update_add v i x y).symm
    map_update_smul' := fun v i c x => by
      refine tendsto_nhds_unique (hq _) (((hq _).const_smul c).congr fun s => ?_)
      exact ((p s k).map_update_smul v i c x).symm }
  obtain ⟨C,hC⟩ := (hp k).bound
  have hb (v) : ‖Q v‖ ≤ C * ∏ j, ‖v j‖ := by
    apply le_of_tendsto (hq v).norm
    filter_upwards [hC] with s hs
    rw [norm_one,mul_one] at hs
    exact ((p s k).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hs (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  exact ⟨Q.mkContinuous C hb,hq⟩

def Converges (l : Filter ι) (p : ι → FormalMultilinearSeries ℝ X H)
    (q : FormalMultilinearSeries ℝ X H) : Prop :=
  ∀ k v, Tendsto (fun s => p s k v) l (𝓝 (q k v))

theorem limits [l.NeBot] {p : ι → FormalMultilinearSeries ℝ X H}
    (hp : BoundedCoeff l p) (h : ∀ k v, ∃ x, Tendsto (fun s => p s k v) l (𝓝 x)) :
    ∃ q, Converges l p q := by
  choose q hq using fun k => limit_map hp k (h k)
  exact ⟨q,hq⟩

theorem growth [l.NeBot] {p : ι → ℤ → FormalMultilinearSeries ℝ X H}
    {q : ℤ → FormalMultilinearSeries ℝ X H} (hp : Growth l p)
    (h : ∀ i, Converges l (fun s => p s i) (q i)) :
    Growth (pure ()) (fun _ => q) := by
  intro k δ hδ
  obtain ⟨C,hC,hb⟩ := hp k δ hδ
  refine ⟨C,hC,Eventually.of_forall fun _ i => ?_⟩
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hC (discount_pos _ _).le)
  intro v
  apply le_of_tendsto (h i k v).norm
  filter_upwards [hb] with s hs
  exact ((p s i k).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hs i) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit
end
