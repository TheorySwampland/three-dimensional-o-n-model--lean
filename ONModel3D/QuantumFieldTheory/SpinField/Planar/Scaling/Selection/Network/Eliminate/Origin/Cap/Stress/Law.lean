module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Full
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The word law on the lattice. For one report network the motion of any
number of separated marks equals the strain paired with the report tensor
of a fixed small width, up to a positive power of that width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Response (mesh)
open Equator.Trace.Source.Local.Report.External
open Equator.Trace.Source.Local.Report.External.Shell
open Selection.Observation.Estimate.Discrete.Change
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential probe continuous_probe)
open Selection.Observation.Estimate.Ward.Detector (point)
open Law (Spread measured motion linearized frozen measured_sub measured_bound width_local)
open scoped Topology

variable {ν : Grid.Law}

/-- The error of the word law for one configuration of marks `x`, one
stream `P` and the root cells `R`. -/
def defect (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (Y : Grid.Marks) (k : ℕ)
    (α κ A ε : ℝ) (n : ℕ) {m : ℕ} (l : Fin m → Fin 2) (x : Fin m → Site)
    (v : Fin m → Point 2) (P : Potential) (R : Finset Site) : ℝ :=
  let h := reportScale α κ n
  let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
  drift ν z n h (point (mesh n) ∘ x) v l -
    measured ν (tensor W ν Y k A n ε) P n R (probe z n h l x)

/-- Admissible marks, velocities and root cells at the mesh `n`. -/
structure Placed (α κ A ρ K : ℝ) (n N : ℕ) {m : ℕ} (x : Fin m → Site)
    (v : Fin m → Point 2) (P : Potential) (R : Finset Site) : Prop where
  positive : 0 < N
  region : Region P (point (mesh n) ∘ x) v n (reportScale α κ n * depth A (reportScale α κ n)) R
  inside : R ⊆ box N
  marks : ∀ i, ‖point (mesh n) (x i)‖ ≤ (N:ℝ)/n
  support : Supported P ((N:ℝ)/n)
  spread : Spread ⌊ρ*n⌋₊ x R
  smooth : ∀ i j q, q ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ q (P i j) y‖ ≤ K

/-- The network moves every word of separated marks. -/
def Moves (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (Y : Grid.Marks) (k : ℕ)
    (α κ A : ℝ) : Prop :=
  ∀ (m : ℕ) {ρ d K : ℝ}, 0 < ρ → ρ ≤ 1 → 0 < d → 0 < K →
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      ∀ {N : ℕ} {x : Fin m → Site} {v : Fin m → Point 2} {P : Potential} {R : Finset Site},
        (N:ℝ)/n ≤ d → Placed α κ A ρ K n N x v P R → ∀ l : Fin m → Fin 2,
          |defect hν W Y k α κ A ε n l x v P R| ≤ B * ε^δ

theorem moves_of_uniform (hν : IsFreeBoundaryState betaChi ν) {k : ℕ} {W : Grid.Window}
    {D α κ A γ c H p β : ℝ} {E : ℕ → ℝ} (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N) (hr : Root.Nets.Planes ν α)
    (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1) (hβ : 0 < β) (hE : ∀ m, 1 ≤ E m)
    (hu : ∀ m, Rigid.More.Uniform m ν W k D β (E m))
    (hU : Uniform ν (Grid.Net.reading W ν (Grid.heights k D) k) A 2040 γ c H p)
    (hv : VaryRoot ν (Grid.Net.reading W ν (Grid.heights k D) k) α κ A 2040 γ c H p) :
    Moves hν W (Grid.heights k D) k α κ A := by
  intro m ρ d K hρ hρ₁ hd hK
  have hA₀ : 0 ≤ A := zero_le_one.trans hA.le
  obtain ⟨δ,B,hδ,hB,hf⟩ := frozen (m := m) hν hk hA₀ hp hU hv hρ hρ₁ hd hK
  obtain ⟨C,hC,hb⟩ := bare (W := W) (Y := Grid.heights k D) hν hk hA₀ hρ hρ₁
  obtain ⟨F,hF,hm⟩ := measured_bound hν hp hA₀ hρ hρ₁ hd hK m
  let τ := min δ (1/2)
  have hτ : 0 < τ := lt_min hδ (by norm_num)
  refine ⟨τ,1+1+B+F*C,hτ,by positivity,?_⟩
  filter_upwards [hf,hb,width_local hν W (Grid.heights k D) hk hA₀ hρ,
    bare_local (W := W) (Y := Grid.heights k D) hν hk hA₀ hρ,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)] with ε hf hb hwl hbl hε hε₁
  have hε₀ : 0 < ε := hε
  have hη : 0 < ε^τ := Real.rpow_pos_of_pos hε₀ _
  have ht := (reportScale_bound hp.alpha hp.kappa).tendsto_zero
  filter_upwards [hf,hb,hwl,hbl,hm,motion hν W hk hc hr hp hA hsize hβ (zero_lt_one.trans_le (hE m))
      (hu m) 1 hK (d := d),
    linearized hν W (Grid.heights k D) hk hp hA₀ hρ hρ₁ hd hK m hη,
    ht.eventually_le_const hη,eventually_gt_atTop 0] with n hf hb hwl hbl hm hj hlin hs hn
  intro N x v P R hN hx l
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hN' : (0:ℝ) < (N:ℝ)/n := div_pos (Nat.cast_pos.mpr hx.positive) hn'
  let h := reportScale α κ n
  let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
  let X := probe z n h l x
  have h₁ := hj hN' hN hx.region hx.inside hx.marks hx.support hx.smooth l
  rw [pow_one] at h₁
  have h₂ := hlin (B := P) hx.positive hN hx.inside hx.spread hx.smooth l
  have h₃ := hf (B := P) hx.positive hN hx.inside hx.spread (fun i j y => hx.smooth i j 2 (by decide) y) l
  have h₄ := hm hx.positive hN hx.inside hx.spread (fun i j y => hx.smooth i j 2 (by decide) y)
    (hwl.sub hbl) hb l
  rw [← measured_sub hν hwl hbl P R (continuous_probe z n h l x)] at h₄
  have hp₁ : ε^δ ≤ ε^τ := Real.rpow_le_rpow_of_exponent_ge hε₀ hε₁ (min_le_left _ _)
  have hp₂ : ε^(1/2:ℝ) ≤ ε^τ := Real.rpow_le_rpow_of_exponent_ge hε₀ hε₁ (min_le_right _ _)
  have h₃' := h₃.trans (mul_le_mul_of_nonneg_left hp₁ hB.le)
  have h₄' := h₄.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp₂ hC.le) hF.le)
  have h₁' := h₁.trans hs
  rw [abs_le] at h₁' h₂ h₃' h₄' ⊢
  unfold defect
  constructor <;> linarith only [h₁'.1,h₁'.2,h₂.1,h₂.2,h₃'.1,h₃'.2,h₄'.1,h₄'.2]

theorem exists_moves (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (k : ℕ) (hk : 4 ≤ (k:ℝ)) (D α κ A : ℝ), Parameters α κ ∧ 1 < A ∧
      Moves hν (Grid.Window.standard k hk) (Grid.heights k D) k α κ A := by
  obtain ⟨α,γ,D,β,E,hα,hα',hγ,hγ',_,hβ,hE,hc,hr,h⟩ := Equator.Rigid.Special.full hν
  obtain ⟨k,hh,hk⟩ := (h.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (4:ℝ))).exists
  let A := 2 / γ
  let κ := γ / 12
  have hA : 0 < A := by unfold A; positivity
  have hAγ : 1 < A*γ := by rw [show A*γ = 2 from div_mul_cancel₀ _ hγ.ne']; norm_num
  have hκ : Parameters α κ :=
    ⟨hα,hα'.le,by unfold κ; positivity,by unfold κ; linarith only [hγ']⟩
  have hs : κ*A*3 < 1 := by unfold κ A; field_simp; norm_num
  have hA₁ : 1 < A := hAγ.trans_le (mul_le_of_le_one_right hA.le hγ')
  have hξ : 0 < 1/200 * (α/20) * κ := by unfold κ; positivity
  obtain ⟨hu,h⟩ := hh hk
  obtain ⟨⟨c,H,hroot,hU⟩,_⟩ := h A κ _ hA hAγ hκ hs (half_pos hξ) (half_lt_self hξ)
  exact ⟨k,hk,D,α,κ,A,hκ,hA₁,moves_of_uniform hν hk hc hr hκ hA₁ hs hβ hE hu hU hroot⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
