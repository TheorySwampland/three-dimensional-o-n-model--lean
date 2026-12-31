module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Vary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Quiet

/-! Conjugating the rounding rule by a signed permutation preserves convergence to each point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open Filter MeasureTheory Metric
open QFTInfra.Foundation (Point)
open Critical NonGaussian Stress.Fixed
open Stress.Fixed.Construction.Mesh.Root (CubeAction)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Table Inner)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled_ball seed_compare)
open Gap (pairing)
open scoped Topology

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X Y : Traction.Remote.Box u g.a} {y : Point 2} {Λ : Table →ₗ[ℝ] ℝ}

open WallFilter.Average (act)

def sampleAt (g : Grid hν u t) (ρ : CubeAction) (n : ℕ) (x : Point 2) :=
  Mixed.lattice ρ.1 ρ.2 (g.cell n ((frame ρ).symm x))

theorem follows (g : Grid hν u t) (ρ : CubeAction) : g.Follows (sampleAt g ρ) := by
  intro x _
  have h := (frame ρ).continuous.continuousAt.tendsto.comp
    (g.follows_cell ((frame ρ).symm x) (Set.mem_univ _))
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  refine h.congr fun n => ?_
  rw [sampleAt,Mixed.lattice_at]
  exact funext fun i => frame_apply ρ _ i

theorem sampled_act (g : Grid hν u t) (ρ : CubeAction) (y : Point 2) (Z : Table) (n : ℕ) :
    act ρ (g.read g.cell (place y Z) n) =
      g.read (sampleAt g ρ) (place (frame ρ y) (Mixed.Rotate.turn ρ Z)) n := by
  have he : sampleAt g ρ n ∘ (fun x => x + frame ρ y) ∘ (cubeMatrix ρ.1 ρ.2).mulVec =
      Mixed.lattice ρ.1 ρ.2 ∘ g.cell n ∘ (fun x => x + y) := by
    funext x
    have hf : (cubeMatrix ρ.1 ρ.2).mulVec x = frame ρ x :=
      (Stress.Fixed.Construction.Mesh.Grid.Cube.frame_apply ρ.1 ρ.2 x).symm
    simp only [Function.comp_apply,sampleAt,hf,← map_add,
      ContinuousLinearEquiv.symm_apply_apply]
  simp only [Grid.read,place,Mixed.Rotate.turn,sample_push,Function.comp_assoc,he]
  rfl

theorem rotated_zero (K : Column g) {τ : ℕ → Observable} (h : Controlled g τ y)
    {π : ℕ → Point 2 → Site} (hπ : g.Follows π)
    (ρ : CubeAction) (i j : Fin 3) :
    Tendsto (fun p : ℝ × ℕ => value g τ π (place y (Mixed.Rotate.error K ρ i j p.1)) p.2)
      ((𝓝[>] 0).curry (u : Filter ℕ)) (𝓝 0) := by
  obtain ⟨r,hr,D,hD,hc⟩ := h
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  let δ := (ε/4)/D
  have hδ : 0 < δ := div_pos (by positivity) hD
  filter_upwards [Mixed.Rotate.negligible K ρ i j hr hδ] with e he
  filter_upwards [hc hπ he.1 he.2 δ hδ] with n hn
  rw [Real.dist_eq,sub_zero]
  exact hn.trans_lt (by unfold δ; rw [mul_add,mul_div_cancel₀ _ hD.ne']; linarith only [hε])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
end

/-! A signed stress probe paired with two separated boxes reads the corresponding tensor component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open Filter MeasureTheory Metric
open QFTInfra.Foundation (Point)
open Critical NonGaussian Stress.Fixed
open Stress.Fixed.Construction.Mesh.Root (CubeAction)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Table Inner)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled_ball seed_compare)
open Gap (pairing)
open scoped Topology

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X Y : Traction.Remote.Box u g.a} {y : Point 2} {Λ : Table →ₗ[ℝ] ℝ}

open WallFilter.Average (act)

theorem entry (K : Column g) {B : ℝ} {hB : 0 ≤ B} {ρ : CubeAction}
    (hx : X.point = 0) (hsep : 10*(2*X.size+Y.size) < ‖Y.point‖)
    (hy : Traction.Dual.Free (2*X.size) Y.size Y.point (frame ρ y))
    (hΛ : Traction.Remote.Samples hν (g.mesh g.follows_cell hB) (X.placed * Y.placed) u Λ)
    (hS : Traction.Dual.View hν g.F g.p K.system K.tensor K.table K.step K.M K.δ
      (2*X.size) Y.size Y.point Λ)
    (hpos : 0 < X.size) (i j : Fin 3) :
    Tendsto (fun p : ℝ × ℕ => pairing ν
      (act ρ (g.read g.cell (place y (Traction.scaled K.Δ p.1 (K.table (ρ.1 i) (ρ.1 j)))) p.2))
      ((X.placed * Y.placed) p.2)) ((𝓝[>] 0).curry (u : Filter ℕ))
      (𝓝 (sign ρ i * sign ρ j * Radial.Vertical.tensor K Λ (frame ρ y) i j)) := by
  let τ := X.placed * Y.placed
  let π := sampleAt g ρ
  have hτ : ∀ᶠ n in u, IsBoundedObservable (τ n) := by
    filter_upwards [X.bounded,Y.bounded] with n hn hn' using hn.mul hn'
  have hc := surround g hx hsep hy hpos
  have hv := vary K hτ hΛ hc (follows g ρ) i j (hS.entry_limit hy i j)
  have hz := rotated_zero K hc (follows g ρ) ρ i j
  have he := hz.add (hv.const_mul (Mixed.Rotate.coefficient ρ i j))
  rw [zero_add] at he
  refine he.congr' (eventually_curry_iff.mpr (Eventually.of_forall fun e => ?_))
  let Z := Mixed.Rotate.turn ρ (Traction.scaled K.Δ e (K.table (ρ.1 i) (ρ.1 j)))
  let W := Traction.scaled K.Δ e (K.table i j)
  let c := Mixed.Rotate.coefficient ρ i j
  let v := frame ρ y
  filter_upwards [value_sub g hτ π (place v Z) (c • place v W)] with n hn
  change value g τ π (place v (Mixed.Rotate.error K ρ i j e)) n +
    c * value g τ π (place v W) n = _
  have hf : place v (Mixed.Rotate.error K ρ i j e) = place v Z - c • place v W := by
    rw [Mixed.Rotate.expand,map_sub,map_smul]
  rw [hf,hn]
  have hs : value g τ π (c • place v W) n = c * value g τ π (place v W) n := by
    rw [value,value,Grid.read,sample_smul,Gap.pairing_smul]
    rfl
  rw [hs,sub_add_cancel,sampled_act]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
