module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Total.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Local.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Local.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input

/-! The error of one block vanishes for fine windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Block

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation Filter Critical NonGaussian
open StatisticalMechanics.PhaseDiagram
open Height.Minimum

variable {ν : Grid.Law} {C M ε u m ℓ : ℝ}

theorem fixed_precision (hm : 100 ≤ m) :
    ∃ M : ℝ, 0 < M ∧ ∀ (β : ℝ) (ν : Grid.Law), Row β ν → ∀ (N : Nets), N.Comparable →
      ∀ (ω : Nets.Sample) (b : Bool) (w : Point 2) (a : Coefficient),
        Height.Minimum.bounded a → ∀ i : Nets.Label,
        let x := profile N w a
        0 < N.varying ω b x i ∧ precision N ν ω b x i ≤ M / boxSum ν (width ⌊m * N.length b⌋₊) := by
  have hp : 0 < m := by linarith
  have hs := slidingConstant_pos
  have hcap := Band.cap_pos
  refine ⟨Band.cap * (slidingConstant * (3*m)^2),by positivity,?_⟩
  intro β ν hν N hn ω b w a ha i
  refine ⟨zero_lt_one.trans_le (Band.varying_bounds N ω b w ha i).1,
    (Band.precision_bounds hν hn ω b w ha i).2.trans ?_⟩
  let B := width ⌊m * N.length b⌋₊
  let l := 2 * ⌊N.length b⌋₊
  obtain ⟨hl,h₁,h₂⟩ := Band.radius_ratio hm (N.length_four b)
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hb : l ≤ B := by
    have he := (le_div_iff₀ hl').mp (show 1 ≤ (B:ℝ)/l by linarith only [hm,h₁])
    rw [one_mul] at he
    exact_mod_cast he
  have hb' : 0 < (B:ℝ) := hl'.trans_le (Nat.cast_le.mpr hb)
  have hX := hν.boxSum_pos B
  have hY := hν.boxSum_pos l
  have ha' : boxSum ν B ≤ slidingConstant * (3*m)^2 * boxSum ν l := by
    refine ((div_le_iff₀ (sq_pos_of_pos hb')).mp
      (hν.boxSum_scale hl hb)).trans ?_
    calc
      _ = slidingConstant * ((B:ℝ)/l)^2 * boxSum ν l := by
        field_simp
        exact mul_comm _ _
      _ ≤ _ := by gcongr
  rw [div_le_div_iff₀ hY hX,mul_assoc]
  exact mul_le_mul_of_nonneg_left ha' hcap.le

private theorem cutoff_bounds {B : ℕ} (hu : 0 < u) (hu' : u ≤ 1)
    (hB : 4 ≤ u*B) :
    let t := ⌊u*(B:ℝ)/2⌋₊
    1 ≤ t ∧ t ≤ B ∧ (B:ℝ)/t ≤ 4/u := by
  let t := ⌊u*(B:ℝ)/2⌋₊
  have ht : 1 ≤ t := Nat.le_floor (by push_cast; linarith)
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have hT : (t:ℝ) ≤ u*B/2 := Nat.floor_le (by positivity)
  have hb : (t:ℝ) ≤ B := by
    linarith [mul_le_of_le_one_left (Nat.cast_nonneg B) hu']
  refine ⟨ht,by exact_mod_cast hb,(div_le_div_iff₀ ht' hu).mpr ?_⟩
  rw [mul_comm (B:ℝ)]
  linarith only [hB,Nat.lt_floor_add_one (u*B/2)]

private theorem approximation {k B t : ℕ}
    (hν : Row β ν) (hC : 0 < C) (hM : 0 < M)
    (ht : 1 ≤ t) (hb : t ≤ B) (hr : (B:ℝ)/t ≤ 4/u)
    (hk : C * M * (4/u)^3 / (k:ℝ) ≤ ε) :
    C * (B:ℝ)^3 * M / boxSum ν B * (boxSum ν t / (t:ℝ)^3) * (1 / (k:ℝ)) ≤ ε := by
  have hp := hν.boxSum_pos B
  have he := hν.boxSum_mono hb
  have h₁ : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  calc
    _ ≤ C * (B:ℝ)^3 * M / boxSum ν B * (boxSum ν B / (t:ℝ)^3) * (1 / (k:ℝ)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (by positivity))
          (by positivity)) (by positivity)
    _ = C * M * ((B:ℝ)/t)^3 / (k:ℝ) := by
      rw [one_div,← div_eq_mul_inv]
      congr 1
      field_simp
    _ ≤ _ := (show C * M * ((B:ℝ)/t)^3 / (k:ℝ) ≤ C * M * (4/u)^3 / (k:ℝ)
      by gcongr).trans hk

theorem pulse_scale (hm : 100 ≤ m)
    (hC : 0 < C) (hM : 0 < M) (hε : 0 < ε) (hu : 0 < u) (hu' : u ≤ 1) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ ℓ : ℝ in atTop, ∀ (β : ℝ) (ν : Grid.Law), Row β ν →
      let B := width ⌊m * ℓ⌋₊
      let t := ⌊u*(B:ℝ)/2⌋₊
      1 ≤ t ∧ t ≤ B ∧
        C * (B:ℝ)^3 * M / boxSum ν B * (boxSum ν t / (t:ℝ)^3) * (1 / (k:ℝ)) ≤ ε ∧
        ∀ N : Nets, N.k = k → N.Comparable → ∀ b, N.length b = ℓ → ∀ q,
          N.length q / N.k ≤ u * B / 256 ∧ 4 * (N.k:ℝ)^2 ≤ N.length q ∧
            N.length q ≤ 3/10 * (B:ℝ) := by
  have hr := (tendsto_const_div_atTop_nhds_zero_nat (C*M*(4/u)^3)).eventually_le_const hε
  filter_upwards [hr,tendsto_natCast_atTop_atTop.eventually_ge_atTop (512/u),
    eventually_gt_atTop 0] with k hk hku hk'
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (4/u),
    eventually_ge_atTop (8*(k:ℝ)^2)] with ℓ hℓ hℓu hℓk β ν hν
  let B := width ⌊m*ℓ⌋₊
  have hb : m*ℓ ≤ B := (Band.block_bounds hm hℓ).1
  have hh : 100 * ℓ ≤ B := (mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ ℓ)).trans hb
  have ht : 4 ≤ u*B :=
    (div_le_iff₀' hu).mp (hℓu.trans (by linarith : ℓ ≤ B))
  obtain ⟨h₁,h₂,h₃⟩ := cutoff_bounds hu hu' ht
  refine ⟨h₁,h₂,approximation hν hC hM h₁ h₂ h₃ hk,?_⟩
  intro N hn hc b he q
  have hlo := hc b q
  have hup := hc q b
  rw [he] at hlo hup
  rw [hn]
  refine ⟨?_,by linarith only [hℓk,hlo],by linarith only [hup,hh,hℓ]⟩
  rw [div_le_iff₀ (by positivity : (0:ℝ) < k)]
  have hcost := mul_le_mul_of_nonneg_right ((div_le_iff₀' hu).mp hku) (Nat.cast_nonneg B)
  linarith only [hcost,hup,hh,hℓ]

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Pulse

section

variable {β : ℝ}

open MeasureTheory Filter StatisticalMechanics Critical NonGaussian
open Height.Distance Block
open scoped ENNReal Classical

variable (β) in
/-- The deletion cost and the smooth approximation error, before
accounting for the factor one half in the information estimate. -/
def Loss (ν : Grid.Law) (M δ u C : ℝ) (L : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] {N : Nets} {r : ℕ} {ω : Nets.Sample}
    {b : Bool} {j : I → Nets.Label} {A B D : Finset I}
    {y v : Site} {J : Finset Site} {x : Profile},
    Block.Panel N r ω b j D y L v → J ∈ pinsets v →
    A ⊆ D → B ⊆ D → Disjoint A B →
    (∀ e, N.length e / N.k ≤ u * width L / 256 ∧
      4 * (N.k:ℝ)^2 ≤ N.length e ∧ N.length e ≤ 3/10 * (width L:ℝ)) →
    (∀ i ∈ D, precision N ν ω b x (j i) ≤ M / boxSum ν (width L)) →
    let t := ⌊u * (width L:ℝ) / 2⌋₊
    Cell.defect β N ν r ω b j A B y L v J x ≤
      4 * δ + C * (width L:ℝ)^3 * M / boxSum ν (width L) *
        (boxSum ν t / (t:ℝ)^3) * (1 / (N.k:ℝ))

theorem residualFamily_of_loss
    (h : ∀ M δ : ℝ, 0 < M → 0 < δ →
      ∃ u C : ℝ, 0 < u ∧ u ≤ 1 ∧ 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ (β : ℝ) (ν : Grid.Law),
        Row β ν → (width L:ℝ) * Thermal.m β ≤ 1 → Loss β ν M δ u C L) :
    Block.ResidualFamily := by
  intro m D ε hm _ _ hε
  obtain ⟨M,hM,hp⟩ := Block.fixed_precision hm
  obtain ⟨u,C,hu,hu',hC,hr⟩ := h M (ε/4) hM (by positivity)
  have hc := Block.pulse_scale hm hC hM hε hu hu'
  have hm' : 0 < m := by linarith only [hm]
  have hh : Tendsto (fun ℓ : ℝ => ⌊m * ℓ⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hm')
  filter_upwards [hc] with k hk _hk
  refine ⟨1 / (3*m),by positivity,?_⟩
  filter_upwards [hk,hh.eventually hr,eventually_ge_atTop 4] with ℓ he hL hℓ' β ν hν hmass
  have hw : (width ⌊m*ℓ⌋₊:ℝ) * Thermal.m β ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (Block.Band.block_bounds hm hℓ').2
      (m_nonneg (Length.in_band hν.band))).trans ?_
    rw [← mul_assoc (3:ℝ) m ℓ,mul_assoc (3*m) ℓ]
    exact (le_div_iff₀' (by positivity)).mp hmass
  have hℓ := he β ν hν
  intro I _ N hn _ r ω b hb L j A y v p w _ J hJ a ha x
  subst k
  have h₁ := hℓ.2.2.2 N rfl p.comparable b hb
  have h₃ := hp β ν hν N p.comparable ω b w a (bounded_of_extension ha)
  have hx : ∀ i ∈ A, 0 < N.varying ω b x (j i) := fun i _ => (h₃ (j i)).1
  have hq : ∀ i ∈ A, precision N ν ω b x (j i) ≤ M / boxSum ν (width L) :=
    fun i _ => by
      rw [show L = ⌊m * N.length b⌋₊ from congrArg (fun t : ℝ => ⌊m*t⌋₊) hb.symm]
      exact (h₃ (j i)).2
  have hi : innerRows N ω y L v j A ⊆ A := fun _ h => (mem_innerRows.mp h).1
  have ho : outerRows N ω y L v j A ⊆ A := fun _ h => (mem_outerRows.mp h).1
  refine (residualSplit hν N r ω b j A y L v J x p hJ
    (fun e => (h₁ e).2.1) (fun e => (h₁ e).2.2) hx).trans ?_
  have hd := hL β ν hν hw p hJ hi ho disjoint_rows h₁ hq
  refine add_le_add (add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
  refine (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (hd.trans ?_)
  exact (add_le_add le_rfl hℓ.2.2.1).trans_eq (by ring)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse
end
