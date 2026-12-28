module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Frame

/-! Read the first nonvanishing coefficient of the physical
period directly from the discrete return map. The matrix in the
measured equations is the increment of one period. Its logarithm
is taken only in a finite jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Terminal Measured Selection.Valuation MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries complexSeries_constant
  Dependent scalar)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read evaluate)

variable {ι α : Type} [Fintype ι] [DecidableEq ι]
    {F : ι → MvPowerSeries ι ℝ} {T : Observation ι α}

def Discrete (F : ι → MvPowerSeries ι ℝ) (T : Observation ι α) : Prop :=
  ∀ N : ℕ, ∃ M ≥ N, let A := QuotientRing ι F M
    ∃ q : α → A × A, ∀ n ≤ M, ∀ ψ : A →ₐ[ℝ] RealJet n,
      let y := readPair ψ ∘ q
      Equation T (position ψ) y ∧ ∃ K, Frame ψ (generator T y) K

theorem Discrete.reading (h : Discrete F T) : QuotientReading F T := by
  intro z N
  obtain ⟨M,hM,q,ht⟩ := h N
  refine ⟨M,hM,(q z).1,(q z).2,fun n hn a _ hl hf => ?_⟩
  let ψ := evaluate F M _ hn hl hf
  exact (ht n hn ψ).1.agrees (evaluated_X hn a hl hf) z

theorem Discrete.marker (h : Discrete F T)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0) :
    MarkerAlong (fun i => complexSeries ι (F i)) T.response := by
  intro a ha n hf
  obtain ⟨M,hn,q,ht⟩ := h n
  have hl : IsLocalHom ((readJet n).comp a) := by
    have := readJet_local n
    exact ⟨fun x hx => isUnit_of_map_unit a x (isUnit_of_map_unit (readJet n) _ hx)⟩
  let ψ := evaluate F M ((readJet n).comp a) hn hl hf
  let y := readPair ψ ∘ q
  let D := generator T y
  have hx (i : ι) : position ψ i = reduction n (a (MvPowerSeries.X i)) :=
    evaluated_X hn a hl hf i
  obtain ⟨he,K,hK⟩ := ht n hn ψ
  have hD : Infinitesimal D := he.infinitesimal (hK.initial he hd)
  have hH := normalized_columns hK.base
  have hv : TopLayer (columns K (velocityJet n a) - velocityJet n a) := by
    apply top_velocity
    simpa only [hx] using hK.velocity
  let G := fun i => complexSeries ι (F i)
  have hu (w : Column ι n) :
      columns K (linearization G a n w) = evolution (log D) (columns K w) := by
    apply intertwining
    intro j
    rw [evolution_log hD]
    refine Eq.trans ?_ (hK.period j)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show G i = complexSeries ι (F i) from rfl,complexSeries_pderiv]
    rfl
  refine ⟨log D,columns K,log_infinitesimal hD,hH,hv,hu,?_⟩
  have hi (w) := hu w
  simp only [evolution_log hD] at hi
  exact (tangent ha hf hD hH hv hi).trans (he.velocity hx)

theorem Discrete.probe (h : Discrete F T)
    (hz : ∀ i, constantCoeff (F i) = 0) (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (hg : Branch.Growth T) : AnalyticProbe (fun i => complexSeries ι (F i)) := by
  have h0 (i) : constantCoeff (complexSeries ι (F i)) = 0 := by
    rw [complexSeries_constant,hz,Complex.ofReal_zero]
  exact ObservationRing.probe (ObservationRing.centered_growth hg)
    (ObservationRing.centered_marker (h.marker hd)) h0 (fun _ => rfl)
    (ObservationRing.centered_jets h.reading.jets)

theorem Discrete.generators (h : Discrete F T)
    (hz : ∀ i, constantCoeff (F i) = 0) (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (hg : Branch.Growth T) :
    ∃ r : ℕ, ∃ g : Fin r → (ι → ℝ) → ℝ, (∀ i, AnalyticAt ℝ (g i) 0) ∧
      ∀ z, z ∈ Ideal.span (Set.range fun i => scalar (g i)) ↔
        Dependent (fun i => complexSeries ι (F i)) z :=
  real_generators_of_probe (h.probe hz hd hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
