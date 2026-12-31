module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Sheet

/-! A lifted quantity has an analytic representative with the same geometric weight. The extra factor is required on the subset where the quantity is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Set

variable {κ P Q : Type} [MeasurableSpace P] [MeasurableSpace Q]
    {F : Frame κ} {o : F.Tables} (t : Gain F o)

def Lift (S : F.Quantity o P) (n : P → ℕ) (E : Set P := univ) : Prop :=
  ∃ T : F.Quantity t.sheet P, T.weight = S.weight ∧
    ∀ V p, p ∈ E → T.form (boost t.a V) p = t.a^(n p) * S.form V p

theorem scalar_lift (S : F.Quantity o P) (E : Set P := univ) : t.Lift S (fun _ => 0) E := by
  refine ⟨t.scalar S,rfl,fun V p _ => ?_⟩
  change S.form (boost t.a⁻¹ (boost t.a V)) p = _
  rw [cancel t.one,pow_zero,one_mul]

theorem read (σ : P → Family) (hσ : Measurable σ) (E : Set P := univ) :
    t.Lift (F.read o σ hσ) (fun p => total (σ p)) E :=
  ⟨F.read t.sheet σ hσ,rfl,fun _ _ _ => rfl⟩

variable {t} {S T : F.Quantity o P} {E U : Set P} {m n : P → ℕ}

theorem Lift.on (h : t.Lift S m E) (hu : U ⊆ E) : t.Lift S m U := by
  obtain ⟨X,hx,he⟩ := h
  exact ⟨X,hx,fun V p hp => he V p (hu hp)⟩

theorem Lift.pull (h : t.Lift S m E) (σ : Q → P) (hσ : Measurable σ)
    {D : Set Q} (hd : ∀ q ∈ D, σ q ∈ E) :
    t.Lift (S.pull σ hσ) (fun q => m (σ q)) D := by
  obtain ⟨X,hx,he⟩ := h
  exact ⟨X.pull σ hσ,congrArg (fun c => c.pull σ hσ) hx,fun V q hq => he V _ (hd q hq)⟩

theorem Lift.mul (h : t.Lift S m E) (h' : t.Lift T n E) :
    t.Lift (S.mul T) (fun p => m p + n p) E := by
  obtain ⟨X,hx,he⟩ := h
  obtain ⟨Y,hy,hf⟩ := h'
  refine ⟨X.mul Y,congrArg₂ Weight.mul hx hy,fun V p hp => ?_⟩
  change X.form _ p * Y.form _ p = _ * (S.form V p * T.form V p)
  rw [he V p hp,hf V p hp,pow_add,mul_mul_mul_comm]

theorem Lift.weigh (h : t.Lift S m E) (T : F.Quantity o P) (hT : T.weight = Weight.one) :
    t.Lift (S.weigh T hT) m E := by
  obtain ⟨X,hx,he⟩ := h
  refine ⟨X.weigh (t.scalar T) hT,hx,fun V p hp => ?_⟩
  change X.form _ p * T.form (boost t.a⁻¹ (boost t.a V)) p = _ * (S.form V p * T.form V p)
  rw [he V p hp,cancel t.one,mul_assoc]

theorem Lift.sum {ι : Type} [Fintype ι] {f : ι → F.Quantity o P} {c : Weight P}
    (hc : ∀ i, (f i).weight = c) (h : ∀ i, t.Lift (f i) m E) :
    t.Lift (Symbol.sum f c hc) m E := by
  choose X hx he using h
  refine ⟨Symbol.sum X c (fun i => (hx i).trans (hc i)),rfl,fun V p hp => ?_⟩
  change ∑ i, (X i).form _ p = _ * ∑ i, (f i).form V p
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => he i V p hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end
