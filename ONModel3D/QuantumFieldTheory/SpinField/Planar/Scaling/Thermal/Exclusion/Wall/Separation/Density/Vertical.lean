module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Path

/-! Move the upper source along the vertical line while the lower
source remains fixed. Near the starting position both points lie
inside a single lower cube at a positive distance from its boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open Filter MeasureTheory StatisticalMechanics
open scoped Topology
open Stress.Fixed.Construction (boxWord)
open Stress.Fixed.Gap.Compact (ApartAt)
open QFTInfra.LatticeMaximalCorrelation renaming translate → shiftConfig

variable {r q d : ℕ} {a : ℤ}

def vertical (a : ℤ) (X : Reading) (σ : Spin) := X (shiftConfig (Pi.single 2 a) σ)

def centers (a : ℤ) : Fin 2 → Site := ![Pi.single 2 a,0]

theorem place (X Y : Reading) (d : ℕ) (a : ℤ) :
    behind d (boxWord (centers (a+d)) ![X,Y]) =
      fun σ => vertical a X σ * behind d Y σ := by
  funext σ
  simp only [behind_translate,boxWord,Fin.prod_univ_two,centers,Matrix.cons_val_zero,
    Matrix.cons_val_one,vertical]
  have h₀ : shiftConfig 0 (shiftConfig (-(Pi.single 2 (d:ℤ) : Site)) σ) =
      shiftConfig (-(Pi.single 2 (d:ℤ) : Site)) σ := by
    funext z
    simp [shiftConfig]
  have h₁ : shiftConfig (Pi.single 2 (a+d)) (shiftConfig (-(Pi.single 2 (d:ℤ) : Site)) σ) =
      shiftConfig (Pi.single 2 a) σ := by
    funext z
    unfold shiftConfig
    congr 1
    rw [← add_assoc,Pi.single_add]
    abel
  exact congrArg₂ (· * ·) (congrArg X h₁) (congrArg Y h₀)

theorem inside (h₁ : 20 * (q:ℤ) < a) (h₂ : a+4*q < r) :
    ApartAt (centers a) (fun _ => q) ∧
      ∀ j, move (centers a j) (box (4*q)) ⊆ box (r-1) := by
  have ha : 0 ≤ a := by omega
  have hn : ‖(Pi.single 2 a : Site)‖ = (a:ℝ) := by
    rw [Pi.norm_single,Int.norm_eq_abs,abs_of_nonneg (by exact_mod_cast ha)]
  have ht : 10 * ((q:ℝ) + q) < (a:ℝ) := by
    have : 20 * (q:ℝ) < (a:ℝ) := by exact_mod_cast h₁
    linarith
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [centers,hn] using ht
    · simpa [centers,hn] using ht
    exact (hij rfl).elim
  intro j z hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
  change centers a j + y ∈ box (r-1)
  apply Critical.mem_box_norm.mpr
  refine (norm_add_le ..).trans ((add_le_add
    (show ‖centers a j‖ ≤ (a:ℝ) from ?_) (Critical.mem_box_norm.mp hy)).trans ?_)
  · fin_cases j
    · exact hn.le
    change ‖(0:Site)‖ ≤ _
    rw [norm_zero]
    exact_mod_cast ha
  exact_mod_cast (show a + ↑(4*q : ℕ) ≤ ((r-1 : ℕ) : ℤ) by omega)

variable {ι : Type*} {l : Filter ι} {N R L : ι → ℕ} {x : ι → ℤ}
    {b c : ℝ}

theorem entry (hn : Tendsto N l atTop)
    (hx : Tendsto (fun i => (x i:ℝ)/N i) l (𝓝 b))
    (hr : Tendsto (fun i => (R i:ℝ)/N i) l (𝓝 c)) (hc : 0 < c)
    (hl : ∀ᶠ i in l, 128*L i ≤ R i) :
    ∀ᶠ u : ℝ in 𝓝 (c/2 - b), ∀ᶠ i in l,
      20 * (L i:ℤ) < x i + ⌊u*N i⌋ ∧ x i + ⌊u*N i⌋ + 4*L i < R i := by
  have hn' : Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [Ioo_mem_nhds (show c/4-b < c/2-b by linarith)
    (show c/2-b < 3*c/4-b by linarith)] with u hu
  have hp := hx.add (Analytic.Walk.rounded hn' u)
  obtain ⟨h₁,h₂⟩ := hu
  filter_upwards [hl,hn'.eventually (eventually_gt_atTop 0),
    (hr.const_mul 1).eventually_lt (hp.const_mul 4) (by linarith),
    (hp.const_mul 4).eventually_lt (hr.const_mul 3) (by linarith)] with i hi hN hv hw
  simp only [← add_div,← mul_div_assoc,div_lt_div_iff_of_pos_right hN,one_mul] at hv hw
  have ha : (R i:ℤ) < 4 * (x i + ⌊u*N i⌋) := by exact_mod_cast hv
  have hb : 4 * (x i + ⌊u*N i⌋) < 3 * (R i:ℤ) := by exact_mod_cast hw
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
end
