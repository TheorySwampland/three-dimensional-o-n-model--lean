module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Rotate.Low
import Mathlib.Tactic.Linarith

/-! The signed template error costs arbitrarily little at any fixed positive observation radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Rotate

open Filter MeasureTheory Metric
open QFTInfra.Foundation (Point)
open Critical NonGaussian Stress.Fixed
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root (CubeAction)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Inner)
open Selection.Network.Mobius.Table
open Selection.Network.Mobius renaming Table → PolynomialTable
open Selection.Network.Eliminate.Origin.Cap
open Equator.Rigid (normalizedKernel)
open Thermal.Infrared.Energy (cut cut_frame)
open scoped Topology

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    (K : Column g) (ρ : CubeAction)

def error (i j : Fin 3) (e : ℝ) := Traction.scaled K.Δ e (difference K ρ i j)

theorem expand (i j : Fin 3) (e : ℝ) :
    error K ρ i j e = turn ρ (Traction.scaled K.Δ e (K.table (ρ.1 i) (ρ.1 j))) -
      coefficient ρ i j • Traction.scaled K.Δ e (K.table i j) := by
  rw [commute]
  simp only [error,difference,Traction.scaled,map_sub,map_smul,smul_sub,smul_comm _ (coefficient ρ i j)]

theorem negligible (i j : Fin 3) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, error K ρ i j e ∈ Clean (ball 0 r) ∧
      Priced hν g.F g.p g.Q (error K ρ i j e) r η := by
  obtain ⟨A,b,hb,hp⟩ := (base K).zero_price hr (difference_clean K ρ i j) (low K ρ i j)
  have ht := ((Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul A
  rw [Real.zero_rpow hb.ne',mul_zero] at ht
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr),ht.eventually_le_const hη] with e he ha
  have hd := mul_le_of_le_one_right he.1.le (by unfold unit; norm_num : unit ≤ 1)
  exact ⟨clean_mono (Traction.inner_unit_ball (by linarith only [hd,he.2,hr] : e*unit ≤ r))
    (Traction.clean_scaled he.1 (difference_clean K ρ i j)),
    (hp e he.1 (by linarith only [he.2])).mono ha⟩

theorem read_sub (g : Grid hν u t) (π : ℕ → Point 2 → Site) (S T : PolynomialTable) (n : ℕ) :
    g.read π (S-T) n = g.read π S n - g.read π T n := by
  funext σ
  exact map_sub _ S T

theorem read_error (i j : Fin 3) (π : ℕ → Point 2 → Site) (e : ℝ) (n : ℕ) :
    g.read π (error K ρ i j e) n =
      g.read π (turn ρ (Traction.scaled K.Δ e (K.table (ρ.1 i) (ρ.1 j)))) n -
      coefficient ρ i j • g.read π (Traction.scaled K.Δ e (K.table i j)) n := by
  rw [expand,read_sub]
  simp only [Grid.read,sample_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Rotate
end
