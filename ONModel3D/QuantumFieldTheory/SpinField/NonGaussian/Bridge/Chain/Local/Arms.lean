module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Sign

/-! The pair of two arms is nonnegative at every triple of distinct points and for two different leg windows. The masses of sums of two separated marks and of two windows isolate the mixed term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open scoped Topology
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {a b ψ φ φ' : Point 2 → ℝ} {x y z X : Point 2}

theorem Around.add (h : Around r δ X φ) (h' : Around r δ X φ') : Around r δ X (φ+φ') := by
  have hz (Y) (hY : (φ+φ') Y ≠ 0) : φ Y ≠ 0 ∨ φ' Y ≠ 0 := by
    by_contra! hn
    exact hY (by rw [Pi.add_apply,hn.1,hn.2,add_zero])
  exact ⟨h.continuous.add h'.continuous,add_nonneg h.nonneg h'.nonneg,
    fun Y hY => (hz Y hY).elim (h.inside Y) (h'.inside Y),fun Y hY => (hz Y hY).elim (h.away Y) (h'.away Y)⟩

/-- The integrand of two separated marks is integrable. -/
theorem split_integrable {G : Point 2 → Point 2 → ℝ} (hφ : Around r δ X φ) (hφ' : Around r δ X φ') (hδ : 0 < δ) (hr : r < t)
    (hs : ∀ Y Z, φ Y ≠ 0 → φ' Z ≠ 0 → δ ≤ dist Y Z)
    (hG : ContinuousOn (fun p : Point 2 × Point 2 => G p.1 p.2) {p | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ X ≠ p.1 ∧ X ≠ p.2 ∧ p.1 ≠ p.2}) :
    Integrable (fun p : Point 2 × Point 2 => φ p.1*(φ' p.2*G p.1 p.2)) (volume.prod volume) := by
  let S : Set (Point 2 × Point 2) := {p | ‖p.1‖ ≤ r ∧ ‖p.2‖ ≤ r ∧ δ ≤ dist p.1 X ∧ δ ≤ dist p.2 X ∧ δ ≤ dist p.1 p.2}
  have hS : IsClosed S := (isClosed_le continuous_fst.norm continuous_const).inter
    ((isClosed_le continuous_snd.norm continuous_const).inter ((isClosed_le continuous_const
      (continuous_fst.dist continuous_const)).inter ((isClosed_le continuous_const
        (continuous_snd.dist continuous_const)).inter (isClosed_le continuous_const (continuous_fst.dist continuous_snd)))))
  have hsub : S ⊆ {p | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ X ≠ p.1 ∧ X ≠ p.2 ∧ p.1 ≠ p.2} := fun p hp => by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hp
    refine ⟨h₁.trans_lt hr,h₂.trans_lt hr,fun h => ?_,fun h => ?_,fun h => ?_⟩
    · rw [h,dist_self] at h₃; linarith only [h₃,hδ]
    · rw [h,dist_self] at h₄; linarith only [h₄,hδ]
    · rw [h,dist_self] at h₅; linarith only [h₅,hδ]
  have hsupp (p : Point 2 × Point 2) (hp : φ p.1*(φ' p.2*G p.1 p.2) ≠ 0) : p ∈ S := by
    have h₁ := left_ne_zero_of_mul hp
    have h₂ := left_ne_zero_of_mul (right_ne_zero_of_mul hp)
    exact ⟨hφ.inside _ h₁,hφ'.inside _ h₂,hφ.away _ h₁,hφ'.away _ h₂,hs _ _ h₁ h₂⟩
  have ho : IsOpen {p : Point 2 × Point 2 | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ X ≠ p.1 ∧ X ≠ p.2 ∧ p.1 ≠ p.2} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter ((isOpen_lt continuous_snd.norm continuous_const).inter
      ((isOpen_ne_fun continuous_const continuous_fst).inter ((isOpen_ne_fun continuous_const continuous_snd).inter
        (isOpen_ne_fun continuous_fst continuous_snd))))
  have hc : Continuous fun p : Point 2 × Point 2 => φ p.1*(φ' p.2*G p.1 p.2) :=
    ContinuousOn.continuous_of_tsupport_subset ((hφ.continuous.comp continuous_fst).continuousOn.mul
      ((hφ'.continuous.comp continuous_snd).continuousOn.mul hG)) ho ((closure_minimal
        (fun p hp => hsupp p hp : Function.support _ ⊆ S) hS).trans hsub)
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : Point 2 × Point 2) r)
    fun p hp => ?_)
  by_contra h
  obtain ⟨h₁,h₂,_⟩ := hsupp p h
  exact hp (mem_closedBall_zero_iff.mpr (by rw [Prod.norm_def]; exact max_le h₁ h₂))

theorem slice_continuous {F : Point 2 → Point 2 → Point 2 → ℝ}
    (hF : ContinuousOn (fun p : Point 2 × Point 2 × Point 2 => F p.1 p.2.1 p.2.2)
      {p | ‖p.1‖ < t ∧ ‖p.2.1‖ < t ∧ ‖p.2.2‖ < t ∧ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}) (hX : ‖X‖ < t) :
    ContinuousOn (fun p : Point 2 × Point 2 => F X p.1 p.2)
      {p | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ X ≠ p.1 ∧ X ≠ p.2 ∧ p.1 ≠ p.2} := by
  have hc : Continuous fun p : Point 2 × Point 2 => (X,p.1,p.2) :=
    continuous_const.prodMk (continuous_fst.prodMk continuous_snd)
  exact hF.comp hc.continuousOn fun p hp => ⟨hX,hp⟩

/-- The mass of two arms with one mark on each side. -/
def splitMass (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Ultrafilter ι) (v : ι → ℕ) (φ φ' a b : Point 2 → ℝ)
    (X : Point 2) : ℝ := ∫ y, φ y*∫ z, φ' z*bothValue ν U v a b X y z

theorem gaze_both_comm (a b : Point 2 → ℝ) (X y z : Point 2) :
    gaze ν U v ![b,a] bothLabels ![X,y,z] = gaze ν U v ![a,b] bothLabels ![X,y,z] := by
  have := gaze_swap (ν := ν) (U := U) (v := v) (a := a) (b := b) (Z := ![X,y,z]) (q := bothLabels) (q' := bothLabels)
    (Equiv.refl (Fin 3)) (.inl fun j => by rcases j with j | j <;> fin_cases j <;> rfl)
  exact this

theorem gaze_both_flip (a b : Point 2 → ℝ) (X y z : Point 2) :
    gaze ν U v ![b,a] bothLabels ![X,z,y] = gaze ν U v ![a,b] bothLabels ![X,y,z] := by
  have := gaze_swap (ν := ν) (U := U) (v := v) (a := a) (b := b) (Z := ![X,y,z]) (q := bothLabels) (q' := bothLabels)
    (Equiv.swap (1 : Fin 3) 2) (.inl fun j => by rcases j with j | j <;> fin_cases j <;> rfl)
  rwa [show ![X,y,z] ∘ (Equiv.swap (1 : Fin 3) 2) = ![X,z,y] by funext j; fin_cases j <;> rfl] at this

theorem legs_comm (a b : Point 2 → ℝ) (X : Point 2) : legsValue ν U v b a X = legsValue ν U v a b X :=
  gaze_swap (ν := ν) (U := U) (v := v) (a := a) (b := b) (Z := fun _ : Unit => X) (q := crossLabel) (q' := crossLabel)
    (Equiv.refl Unit) (.inl fun j => by rcases j with j | j; fin_cases j <;> rfl; rfl)

theorem both_comm (a b : Point 2 → ℝ) (X y z : Point 2) : bothValue ν U v b a X y z = bothValue ν U v a b X y z := by
  rw [bothValue,bothValue,gaze_both_comm,legs_comm a b z,legs_comm a b y]

theorem both_flip (a b : Point 2 → ℝ) (X y z : Point 2) : bothValue ν U v b a X z y = bothValue ν U v a b X y z := by
  rw [bothValue,bothValue,gaze_both_flip,legs_comm a b z,legs_comm a b y]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
