module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Mirror

/-!
# Two annuli in a reflected pairing

Fix the outer integral and move the inner annulus using the local
charge. Symmetry of the reflection form then allows exactly the
same argument on the other side.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ι : Type} {τ : Fin 3 × Fin 3 → ι}
    {H : PointSource.Collection ι} {m : ℕ} {l : Fin m → ι} {y : Config 2 m}
    {V : Point 2 → Point 2} {r : ℝ} {k : ℕ}

open Visitor (unitShell compact_unitShell)
open Visitor.Global (window window_center window_zero scaled_smooth scaled_compact)
open WardFlux.Single (Killing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
    {Y : ι → PointSource n} {t s h : ℝ}

variable {ρ : ι → ι} {τ' : Fin 3 × Fin 3 → ι}
    {W : Point 2 → Point 2} {k' : ℕ}

private theorem remote {v : Point 2} (hv : v ∈ unitShell)
    (ht : 0 < t) (hr : 0 < r) (hsep : t+r < h) (j : Fin 2) :
    2*t < radius (![Flux.reflectedPoint r h v, Flux.pole h] j) := by
  have hh : 0 < h := by linarith
  apply lt_of_lt_of_le _ (Scaling.Collision.norm_le_radius _)
  fin_cases j
  · change 2*t < ‖Flux.reflectedPoint r h v‖
    exact lt_of_lt_of_le (by linarith) (Flux.reflectedPoint_lower hh hr hv)
  · change 2*t < ‖Flux.pole h‖
    rw [Flux.pole_norm hh]
    linarith

theorem Empty.cross_left (hE : Empty H τ) (hH : PointSource.Joint ν Y H)
    (i : ι) (hV : ContDiff ℝ ∞ V) (hK : Killing V)
    (hv : ∀ q : ℝ, 0 < q → ∀ x, V (q • x) = q^k • V x)
    (ht : 0 < t) (hs : 0 < s) (hr : 0 < r) (ht' : t+r < h) (hs' : s+r < h)
    (ρ : ι → ι) (i' : ι) (τ' : Fin 3 × Fin 3 → ι) (D : Point 2 → Tensor) (k' : ℕ) :
    Flux.cross H i τ (weight V Visitor.cutoff) k t ρ i' τ' D k' r h =
      Flux.cross H i τ (weight V Visitor.cutoff) k s ρ i' τ' D k' r h := by
  unfold Flux.cross Flux.integrate
  refine congrArg (fun w => r^(2+k') * w)
    (setIntegral_congr_fun compact_unitShell.measurableSet fun u hu => ?_)
  unfold Flux.density
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine congrArg (fun w => D u a b / 2 * w) ?_
  have hi : Function.Injective ![Flux.reflectedPoint r h u,Flux.pole h] :=
    Matrix.injective_pair_iff_ne.mpr (Flux.pole_ne hr hu)
  simpa only [Flux.atPoint,Flux.integrate,Flux.density,zero_add,Flux.result] using
    hE.result hH i ![ρ (τ' (a,b)),ρ i'] hi hV hK hv ht hs
      (remote hu ht hr ht') (remote hu hs hr hs')

theorem Empty.cross_pair (hE : Empty H τ) (hE' : Empty H τ')
    (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hH : PointSource.Joint ν Y H) (hρ : ∀ a j, (Y (ρ a)).X j = flip ((Y a).X j))
    (i i' : ι) (hV : ContDiff ℝ ∞ V) (hK : Killing V)
    (hv : ∀ q : ℝ, 0 < q → ∀ x, V (q • x) = q^k • V x)
    (hW : ContDiff ℝ ∞ W) (hL : Killing W)
    (hw : ∀ q : ℝ, 0 < q → ∀ x, W (q • x) = q^k' • W x)
    (ht : 0 < t) (hth : 8*t < h) (hs : 0 < s) (hsh : 8*s < h) :
    Flux.cross H i τ (weight V Visitor.cutoff) k t
        ρ i' τ' (weight W Visitor.cutoff) k' s h =
      Flux.cross H i τ (weight V Visitor.cutoff) k (h/256)
        ρ i' τ' (weight W Visitor.cutoff) k' (h/256) h := by
  have hp : 0 < h/256 := by linarith
  have h₁ : h/256+s < h := by linarith
  have h₂ : h/256+h/256 < h := by linarith
  have ha := (weight_continuous hV.continuous).continuousOn (s := unitShell)
  have hb := (weight_continuous hW.continuous).continuousOn (s := unitShell)
  rw [hE.cross_left hH i hV hK hv ht hp hs (by linarith) h₁ ρ i' τ' _ k',
    Flux.cross_symm hν hn hH hρ hp ha k i τ hs hb k' i' τ' h₁,
    hE'.cross_left hH i' hW hL hw hs hp hp (by linarith) h₂ ρ i τ _ k,
    Flux.cross_symm hν hn hH hρ hp hb k' i' τ' hp ha k i τ h₂]

theorem Empty.cross (hE : Empty H τ)
    (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hH : PointSource.Joint ν Y H) (hρ : ∀ a j, (Y (ρ a)).X j = flip ((Y a).X j))
    (i : ι) (hV : ContDiff ℝ ∞ V) (hK : Killing V)
    (hv : ∀ q : ℝ, 0 < q → ∀ x, V (q • x) = q^k • V x)
    (ht : 0 < t) (hth : 8*t < h) (hs : 0 < s) (hsh : 8*s < h) :
    Flux.cross H i τ (weight V Visitor.cutoff) k t
        ρ i τ (weight V Visitor.cutoff) k s h =
      Flux.cross H i τ (weight V Visitor.cutoff) k (h/256)
        ρ i τ (weight V Visitor.cutoff) k (h/256) h :=
  hE.cross_pair hE hν hn hH hρ i i hV hK hv hV hK hv ht hth hs hsh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
