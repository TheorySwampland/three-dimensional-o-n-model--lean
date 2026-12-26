module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream.Kernel

/-! Density of the spins and the central complex Gaussians against a common reference measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream

open Finset MeasureTheory PhaseDiagram Moderate
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ}

open LeeYang (partition prior)

variable [Fintype V] [Fintype E]

def reference (N : ℕ+) (V E : Type) [Fintype V] [Fintype E] : Measure (Base N V E) :=
  (prior V N).prod volume

instance (N : ℕ+) (V E : Type) [Fintype V] [Fintype E] : SigmaFinite (reference N V E) := by
  exact Measure.prod.instSigmaFinite (μ := prior V N) (ν := (volume : Measure (Center E → ℂ)))

namespace Graph

variable (G : Graph N V E)

def density (q : Base N V E) :=
  Real.exp (G.H q.1) / partition G.H * ∏ e, Normal.pdf G.β (G.μ q.1 e) (q.2 e)

theorem density_pos (q : Base N V E) : 0 < G.density q :=
  mul_pos (div_pos (Real.exp_pos _) (LeeYang.partition_pos G.continuous_H))
    (prod_pos fun _ _ => Normal.pdf_pos G.pos _ _)

omit [Fintype V] in
theorem central_continuous : Continuous fun q : Base N V E =>
    ∏ e, Normal.pdf G.β (G.μ q.1 e) (q.2 e) :=
  continuous_finsetProd _ fun e _ => (Normal.continuous_pdf G.β).comp
    (((continuous_apply e).comp (G.continuous_μ.comp continuous_fst)).prodMk
      ((continuous_apply e).comp continuous_snd))

theorem continuous_density : Continuous G.density :=
  (((G.continuous_H.comp continuous_fst).rexp).div_const _).mul G.central_continuous


theorem law_eq : Record.law G.H =
    (prior V N).withDensity (fun σ => ENNReal.ofReal (Real.exp (G.H σ) / partition G.H)) := rfl

theorem pool_eq : G.pool =
    (reference N V E).withDensity (fun q => ENNReal.ofReal (G.density q)) := by
  let d (q : Base N V E) := ∏ e, Normal.pdf G.β (G.μ q.1 e) (q.2 e)
  have hm : Measurable d := G.central_continuous.measurable
  have hp (σ : V → Spin N) : MeasurePreserving (fun C => G.μ σ + C)
      (Measure.pi fun _ : Center E => Normal.gauss G.β 0)
      (volume.withDensity (fun z => ENNReal.ofReal (d (σ,z)))) := by
    have he (i : Center E) := Normal.gauss_eq G.pos (G.μ σ i)
    rw [volume_pi,← pi_density (fun i => (Normal.continuous_pdf_right _ (G.μ σ i)).measurable)
      (fun i z => (Normal.pdf_pos G.pos _ z).le) he]
    exact G.center_preserving σ
  have heq := conditional (μ := Record.law G.H) (f := fun σ C => G.μ σ + C)
    (G.continuous_start.snd.measurable) hm hp
  exact heq.map_eq.trans (prod_density (G.continuous_H.rexp.div_const _).measurable
    (fun x => (div_pos (Real.exp_pos _) (LeeYang.partition_pos G.continuous_H)).le) G.law_eq hm)

end Graph

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream
end
