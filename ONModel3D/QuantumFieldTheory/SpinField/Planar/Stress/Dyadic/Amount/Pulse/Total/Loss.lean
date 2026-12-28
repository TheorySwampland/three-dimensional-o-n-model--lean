module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Scale

/-!
# Choosing the mesh after the projection error tolerance

The precision cap depends on the block multiplier and the state.
After choosing the cap, the pinned-site contribution is made small
by a fixed deletion radius. The smooth approximation then uses a
sufficiently fine report mesh at this same radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory Filter StatisticalMechanics Critical NonGaussian
open Height.Distance Block
open scoped ENNReal Classical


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
    Cell.defect N ν r ω b j A B y L v J x ≤
      4 * δ + C * (width L:ℝ)^3 * M / boxSum ν (width L) *
        (boxSum ν t / (t:ℝ)^3) * (1 / (N.k:ℝ))

theorem ResidualSplit.of_loss {ν : Grid.Law}
    (hs : ResidualSplit ν) (hν : IsFreeBoundaryState betaChi ν)
    (h : ∀ M δ : ℝ, 0 < M → 0 < δ →
      ∃ u C : ℝ, 0 < u ∧ u ≤ 1 ∧ 0 < C ∧ ∀ᶠ L in atTop, Loss ν M δ u C L) :
    ResidualFamily ν := by
  intro m D ε hm _ _ hε
  obtain ⟨M,hM,hp⟩ := fixed_precision hν hm
  obtain ⟨u,C,hu,hu',hC,hr⟩ := h M (ε/4) hM (by positivity)
  have hc := pulse_scale hν hm hC hM hε hu hu'
  have hh : Tendsto (fun ℓ : ℝ => ⌊m * ℓ⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by linarith only [hm] : 0 < m))
  filter_upwards [hc] with k hk
  intro _hk
  filter_upwards [hk,hh.eventually hr] with ℓ hℓ hL
  intro I _ N hn _ r ω b hb L j A y v p w _ J hJ a ha x
  subst k
  have h₁ := hℓ.2.2.2 N rfl p.comparable b hb
  have h₃ := hp N p.comparable ω b w a (bounded_of_extension ha)
  have hx : ∀ i ∈ A, 0 < N.varying ω b x (j i) := fun i _ => (h₃ (j i)).1
  have hq : ∀ i ∈ A, precision N ν ω b x (j i) ≤ M / boxSum ν (width L) :=
    fun i _ => by
      rw [show L = ⌊m * N.length b⌋₊ from congrArg (fun t : ℝ => ⌊m*t⌋₊) hb.symm]
      exact (h₃ (j i)).2
  have hi : innerRows N ω y L v j A ⊆ A := fun _ h => (mem_innerRows.mp h).1
  have ho : outerRows N ω y L v j A ⊆ A := fun _ h => (mem_outerRows.mp h).1
  refine (hs N r ω b j A y L v J x p hJ
    (fun e => (h₁ e).2.1) (fun e => (h₁ e).2.2) hx).trans ?_
  have hd := hL p hJ hi ho disjoint_rows h₁ hq
  refine add_le_add (add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
  refine (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (hd.trans ?_)
  exact (add_le_add le_rfl hℓ.2.2.1).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
