module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Mirror

/-! Only ratios against the terminal sizes enter the shell
system. Replacing a finite initial segment by positive integers
preserves every one of these tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter
open Peak.Wall (terminal tendsto_terminal)
open Thermal.Exclusion.Delete.Exterior (System Motion)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Selection.Threshold (Fiber)
open scoped Topology

variable {u : Ultrafilter ℕ} {N M : ℕ → ℕ}

theorem system_eq {P : Fiber} [CompleteSpace P.E] {C : Frame P (u : Filter ℕ)}
    {S : Motion P} {k : ℕ} {A : ℝ}
    (h : System C S N k A) (he : M =ᶠ[u] N) : System C S M k A := by
  have ratio {r : ℕ → ℕ} {s : ℝ}
      (hr : Tendsto (fun i => (r i:ℝ)/M i) u (𝓝 s)) :
      Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 s) := by
    refine hr.congr' ?_
    filter_upwards [he] with i hi
    rw [hi]
  exact ⟨h.start,h.price,h.positive,fun z _ hh => h.step z _ (ratio hh),
    fun t ht _ hh => h.double t ht _ (ratio hh),
    fun t ht _ hh _ hh' => h.exterior t ht _ (ratio hh) _ (ratio hh'),
    fun t ht _ hh => h.pure t ht _ (ratio hh)⟩

theorem terminal_size {s : ℕ → ℝ} (hs : Tendsto s u atTop) :
    Tendsto (fun i => ((terminal ∘ s) i:ℝ)/Real.exp (s i)) u (𝓝 1) ∧
    ∃ N : ℕ → ℕ, (∀ i, 0 < N i) ∧ terminal ∘ s =ᶠ[u] N ∧
      Tendsto (fun i => (N i:ℝ)/Real.exp (s i)) u (𝓝 1) := by
  have h : Tendsto (fun i => ((terminal ∘ s) i:ℝ)/Real.exp (s i)) u (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp (Real.tendsto_exp_atTop.comp hs)
  let N (i : ℕ) := max (terminal (s i)) 1
  have he : terminal ∘ s =ᶠ[u] N := by
    filter_upwards [(tendsto_terminal.comp hs).eventually_ge_atTop 1] with i hi
    exact (max_eq_left hi).symm
  refine ⟨h,N,fun _ => zero_lt_one.trans_le (le_max_right _ _),he,h.congr' ?_⟩
  filter_upwards [he] with i hi
  rw [hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
