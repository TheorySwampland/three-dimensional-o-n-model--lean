module

public import ONModel3D.StatisticalMechanics.LeeYang.Expansion
public import ONModel3D.StatisticalMechanics.LeeYang.Start
public import ONModel3D.StatisticalMechanics.LeeYang.Stable
public import ONModel3D.StatisticalMechanics.LeeYang.Profile

/-! A real field without a component along the distinguished axis admits
stable approximants. A nonnegative wave interaction preserves this
property, continuity/cone-source.md, lines 48–83 and 102–113. The
constant allows for terms equal to a multiple of the spin norm squared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

open MvPolynomial MeasureTheory

variable {I : Type*} {N : ℕ+} {a : Fin N} {x v b : Axis I N → ℝ}

variable [Fintype I] {H G : (I → Spin N) → ℝ} {f g : I → ℝ} {c : Fin N → ℝ} {τ : ℝ}

def Admits (a : Fin N) (H : (I → Spin N) → ℝ) : Prop :=
  Continuous H ∧ ∃ (x : Axis I N → ℝ) (P : ℕ → MvPolynomial (Axis I N) ℝ) (M r : ℝ),
    x none = 1 ∧ Stable a P ∧ Reads a x P (fun σ => (Real.exp (H σ + r) : ℂ)) M

theorem admits_field (a : Fin N) (h : I → Fin N → ℝ) : Admits a (linearField a h) := by
  have hx : coeffField a h none = 1 := rfl
  obtain ⟨M,hM⟩ := initial_reads a hx
  refine ⟨continuous_linearField _ _,_,_,M,0,hx,stable_initial _ _,?_⟩
  simpa only [signal_coeffField,add_zero,Complex.ofReal_exp] using hM

theorem Admits.shift (h : Admits a H) (r : ℝ) : Admits a (fun σ => H σ + r) := by
  obtain ⟨hc,x,P,M,t,hx,hp,hm⟩ := h
  refine ⟨hc.add continuous_const,x,P,M,t-r,hx,hp,?_⟩
  simpa only [add_assoc,add_sub_cancel] using hm

variable [Nonempty I]

theorem Admits.energy (h : Admits a H) (hf : ∀ i, 0 ≤ f i) (ha : c a = 1)
    (hc : ∀ j, |c j| ≤ 1) (hτ : 0 ≤ τ) :
    Admits a (fun σ => H σ + τ * LeeYang.energy f c σ) := by
  obtain ⟨hh,x,P,M,r,hx,hp,hm⟩ := h
  have hv (j : Fin N) : spatial a f c j none = 0 := by simp [spatial]
  have hs := hp.evolve hv (directions_spatial a hf hc) hτ
  have hl := hm.evolve hx (beam_none f a) hv hτ (tendsto_level I)
  have he (σ : I → Spin N) :
      Complex.exp ((τ:ℂ) * gain a (beam f a) (spatial a f c) σ) *
          (Real.exp (H σ+r) : ℂ) =
        (Real.exp (H σ + τ * LeeYang.energy f c σ + r) : ℂ) := by
    rw [gain_spatial ha,← Complex.ofReal_mul,← Complex.ofReal_exp,
      ← Complex.ofReal_mul,← Real.exp_add,add_comm (τ * _),add_right_comm]
  simp_rw [he] at hl
  exact ⟨hh.add ((continuous_energy f c).const_mul τ),_,_,_,r,hx,hs,hl⟩

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
