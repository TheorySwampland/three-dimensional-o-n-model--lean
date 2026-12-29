module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Smooth

/-! Removing the averaging before applying a central difference on a single mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change
open Displacement
open scoped Topology

variable {ν : Grid.Law} {k n L : ℕ} {W : Grid.Window} {Y : Grid.Marks}
    {A C γ c H p α κ ρ t v ε δ G T τ : ℝ}

private theorem gap (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop,
      let s := ⌊ρ*n⌋₊
      let h := ⌊ρ/2*n⌋₊
      0 < (n:ℝ) ∧ h < s ∧ ρ*n ≤ 4 * ((s-h : ℕ):ℝ) := by
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hρ).eventually_ge_atTop 4,
    eventually_gt_atTop 0] with n hn hn'
  intro s h
  have hs : ρ*n < (s:ℝ)+1 := Nat.lt_floor_add_one _
  have hh : (h:ℝ) ≤ ρ/2*n := Nat.floor_le (by positivity)
  have ht : h < s := by exact_mod_cast (show (h:ℝ) < s by linarith)
  refine ⟨Nat.cast_pos.mpr hn',ht,?_⟩
  rw [Nat.cast_sub ht.le]
  linarith

private theorem price {s h : ℕ} (hρ : 0 < ρ) (hε : 0 < ε)
    (_hn : 0 < (n:ℝ)) (hs : h < s) (hl : ρ*n ≤ 4 * ((s-h : ℕ):ℝ)) :
    (n:ℝ)^4 * (stepCost / ((s-h:ℕ):ℝ) * (3 * (ε / (n:ℝ)^3))) ≤
      (12 * stepCost / ρ) * ε := by
  have hm := Nat.sub_pos_of_lt hs
  have hc := stepCost_pos
  field_simp
  linarith only [hl]

theorem unsmooth (hν : IsFreeBoundaryState betaChi ν) (W : Window) (Y : Marks)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hρ : 0 < ρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      let U := Net.reading W ν Y k
      let Z := atWidth U A n ε
      let R := U ((n:ℝ)*ε) (depth A ε)
      ∀ j, InBox ν ⌊ρ*n⌋₊ (divergence R j) ∧
        (n:ℝ)^4 * Shell.mirror ν (divergence Z j - divergence R j) ⌊ρ*n⌋₊ ≤
          (12 * stepCost / ρ) * ε := by
  filter_upwards [Smooth.layout hA (half_pos hρ),Smooth.remove hν W Y hk hA (half_pos hρ)]
    with ε hr he
  filter_upwards [hr,he,gap hρ] with n hn hb hg
  intro U Z R j
  obtain ⟨hε,hℓ,hM,_,hr',hl',_,_⟩ := hn
  obtain ⟨hn',hs,hw⟩ := hg
  let s := ⌊ρ*(n:ℝ)⌋₊
  let t := ⌊ρ/2*(n:ℝ)⌋₊
  let r := Net.reach (n*ε) (depth A ε)
  let l := ⌊n*ε^8⌋₊
  have hr₁ : 8*r ≤ t := hr'
  have hl₁ : 8*l ≤ t := hl'
  have hR (a b) : InBox ν r (fun σ => R σ a b) :=
    ((net_translates hν W Y hk hℓ hM).original a b).inBox
  have hZ (a b) : InBox ν t (fun σ => Z σ a b) :=
    (average_support hν (hR a b) (S := box l) (f := id) (l := l) (fun _ hx => hx)).enlarge
      (by omega)
  have hx (a b) : InBox ν t (fun σ => (Z - R) σ a b) :=
    (hZ a b).sub ((hR a b).enlarge (by omega))
  refine ⟨InBox.sum (fun a _ => ((hR a j).central hν a).enlarge (by omega)),?_⟩
  rw [← divergence_sub]
  have h₁ := Displacement.divergence_le hν hx j le_rfl hs
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hb a j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h₂
  exact (mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_left h₂ (div_nonneg stepCost_pos.le (Nat.cast_nonneg _))))
    (by positivity)).trans (price hρ hε hn' hs hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical
end
