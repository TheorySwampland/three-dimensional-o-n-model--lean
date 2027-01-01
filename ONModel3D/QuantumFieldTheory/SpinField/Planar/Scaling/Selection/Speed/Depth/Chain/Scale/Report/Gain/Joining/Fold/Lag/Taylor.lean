module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Graph

/-! Recover the moving response from scalar derivatives on a single finite
input polynomial. The outer direction is the measured projection of the
zero-lag column, prior to any table correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Filter Finset Meet Selection.Path Selection.Path.Series Network
open Move
open scoped Topology ENNReal

variable {X T Y G U : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {q : Family ℕ X T} {l : Filter ℕ} {o : T}

theorem scalar_jet [CompleteSpace U] {D : T → U} {a : FormalMultilinearSeries ℝ T U}
    (hd : HasFPowerSeriesAt D a o) (ho : Tendsto (fun s => origin (q s)) l (𝓝 o)) :
    ∀ᶠ s in l, ∀ m n, n ≤ m → ∀ x (L : U →L[ℝ] ℝ),
      L (atTable a o q s n (fun _ => x)) =
        jetValue ((L ∘ D) ∘ (q s).partialSum (m+1)) n x := by
  obtain ⟨R,hR⟩ := hd
  filter_upwards [ho.eventually (Metric.eball_mem_nhds _ hR.r_pos)] with s hs m n hn x L
  have he : (‖origin (q s) - o‖₊ : ℝ≥0∞) < R := by
    simpa [eDist_eq_eNorm_sub] using! hs
  have ht := L.comp_hasFPowerSeriesOnBall (hR.changeOrigin he)
  rw [add_sub_cancel] at ht
  rw [polynomial_at (q s) ht.hasFPowerSeriesAt hn,linear_compose]
  rfl

def realResponse (D : T → G →L[ℝ] U) (q : Family ℕ X T)
    (J : Y →L[ℝ] G) (V : Family ℕ X (X →L[ℝ] Y))
    (L : U →L[ℝ] ℝ) (s n : ℕ) (x y : X) : ℝ :=
  ∑ i ∈ range (n+1),
    jetValue (fun z => L (D ((q s).partialSum (n+1) z)
      (J (V s (n-i) (fun _ => x) y)))) i x

theorem scalar_response [CompleteSpace U] {D : T → G →L[ℝ] U}
    {a : FormalMultilinearSeries ℝ T (G →L[ℝ] U)}
    (hd : HasFPowerSeriesAt D a o) (ho : Tendsto (fun s => origin (q s)) l (𝓝 o))
    (J : Y →L[ℝ] G) (V : Family ℕ X (X →L[ℝ] Y)) :
    ∀ᶠ s in l, ∀ (L : U →L[ℝ] ℝ) n x y,
      L ((atTable a o q ⋄ outer_response J V) s n (fun _ => x) y) =
        realResponse D q J V L s n x y := by
  filter_upwards [scalar_jet hd ho] with s hs L n x y
  rw [realResponse,chain,Series.diag,_root_.sum_apply,map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [outer_response,fixed_row]
  exact hs n i (Nat.le_of_lt_succ (mem_range.mp hi)) x
    (L.comp (ContinuousLinearMap.apply ℝ U (J (V s (n-i) (fun _ => x) y))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
