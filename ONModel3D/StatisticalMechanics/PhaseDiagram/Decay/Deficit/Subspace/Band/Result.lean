module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Band.Cover
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Band.Face
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Band.Geometric
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Band.Uniform
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Mix.Result

/-! The unconditional mixed norm on the actual ordinary and exceptional sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Filter

variable {A ε b C δ η C₀ : ℝ} {R r k f a : ℕ} {p : ℤ} {M : Mesh A R r p ε}
    {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
    {T : Finset (Fin f)} {P : Basis M k b}

/-- First sum the frequency increments on a fixed product of layers. -/
theorem Frequencies.rectangle (h : Frequencies i j ν P C δ) (hδ : 0 < δ)
    (hf : f ≤ 2*r) (ha : a ≤ 2*r) (T : Finset (Fin f)) (l : Fin f → Fin M.B) :
    energyNorm ν.toMeasure (draw ν p) (P.reading (signalAt i j ν R))
      (fun y : M.Position T l => fine (state ν.toMeasure) (signalAt i j ν R)
        (P.projected (signalAt i j ν R)) T y.val) a ≤
      (r:ℝ)^score r a f (C * T.card) 0.0002 * factor δ ^ f := by
  let G (z : M.Choice T l) := (P.band T l z).table i j ν
  have he (y : M.Position T l) :
      fine (state ν.toMeasure) (signalAt i j ν R) (P.projected (signalAt i j ν R)) T y.val =
        fun σ => ∑ z, G z y σ := funext (P.expansion y)
  simp_rw [he]
  refine (energyNorm_sum (P.reading_bounded (signal_bound i j ν R))
    (G := G) (fun z y => ((P.band T l z).front y).bounded) univ a).trans ?_
  refine (sum_le_sum fun z _ => h f hf T l (P.band T l z) a ha).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (P.sum_volume T l hδ) (by positivity)

/-- The logarithmic number of layer choices per slot and the fixed cost of
the dyadic sum fit in the remaining slack, uniformly in both orders. -/
theorem layers_cost (hδ : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, ∀ {A ε : ℝ} {R f a : ℕ} {p : ℤ} (M : Mesh A R r p ε),
      f ≤ 2*r → ∀ u : ℝ, (Fintype.card (Fin f → Fin M.B):ℝ) *
        ((r:ℝ)^score r a f u 0.0002 * factor δ ^ f) ≤ (r:ℝ)^score r a f u 0.0005 := by
  filter_upwards [exp_log (factor δ * (6 / Real.log 2)) (show (0:ℝ) < 0.00015 by norm_num)]
    with r h A ε R f a p M hf u
  have hr := M.scales.r_pos
  have hd := factor_pos hδ
  have hf' : (f:ℝ) ≤ 2*r := by exact_mod_cast hf
  have hh : (factor δ * M.B)^f ≤ (r:ℝ)^(0.0003*(r:ℝ)) := by
    rw [mul_assoc] at h
    exact exp_pow hr (by positivity) ((mul_le_mul_of_nonneg_left
      (by linarith [M.number] : (M.B:ℝ) ≤ (6 / Real.log 2) * Real.log r) hd.le).trans h)
      f (by linarith)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
    mul_comm ((M.B:ℝ)^f), mul_assoc, ← mul_pow]
  exact exp_mul hr le_rfl hh (by positivity) (by unfold score; linarith)

/-- The averaged conditional estimate (3) in slow/subspace.md, for every
fine order and exceptional pattern at once. -/
theorem average (hδ : 0 < δ) (h : Along i j ν η C₀ fun R r =>
    ∀ {p : ℤ} {M : Mesh A R r p ε} (P : Basis M k b), Frequencies i j ν P C δ) :
    Along i j ν η C₀ fun R r => ∀ {p : ℤ} {M : Mesh A R r p ε} (P : Basis M k b),
      Average ν.toMeasure (draw ν p) (P.reading (signalAt i j ν R))
        (bundle A R r p (state ν.toMeasure) (signalAt i j ν R) (P.projected (signalAt i j ν R)))
        r C := by
  refine (h.both (Along.order (layers_cost hδ))).mono ?_
  rintro R r ⟨hf, hl⟩ p M P f hfr T a ha
  have hQ := signal_bound i j ν R
  have hd := factor_pos hδ
  refine le_trans ?_ (hl (a := a) M hfr (C*T.card))
  exact energyNorm_cover (P.reading_bounded hQ) (fine_bounded hQ (P.projected_bounded hQ))
    (P.fine_support (T := T)) (by positivity) ((hf P).rectangle hδ hfr ha T)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
