module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Column

/-! The same stochastic matrix acts on actual pattern probabilities,
formal probabilities, and each of their finite stationary quotients.
A detector reads one column without assuming independence of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter

open Reference Module
open scoped Classical

abbrev Pattern (A : Type) := Σ s : Finset Site, ↥s → A

variable {A ι E : Type} [Fintype A] {c : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Channel c A) (b : Basis ι ℝ E) (D : Detector A E)

section
variable (R : Type) [CommRing R] [Algebra ℝ R]

def update : Module.End R (Pattern A → R) where
  toFun p x := ∑ v, p ⟨K.support x.1,v⟩ * algebraMap ℝ R ((K.block x.1 v).mass x.2)
  map_add' p q := by ext; simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a p := by
    funext x
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

def column : (Pattern A → R) →ₗ[R] (ι → R) where
  toFun p i := ∑ v, p ⟨D.sites,v⟩ * algebraMap ℝ R (b.repr (D.test v) i)
  map_add' p q := by ext; simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a p := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

end

section
variable {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]

theorem update_apply (p : Pattern A → R) (x : Pattern A) :
    update K R p x = ∑ v, p ⟨K.support x.1,v⟩ *
      algebraMap ℝ R ((K.block x.1 v).mass x.2) := rfl

theorem column_apply (p : Pattern A → R) (i : ι) :
    column b D R p i = ∑ v, p ⟨D.sites,v⟩ *
      algebraMap ℝ R (b.repr (D.test v) i) := rfl

theorem update_map (φ : R →ₐ[ℝ] S) (p : Pattern A → R) :
    φ ∘ update K R p = update K S (φ ∘ p) := by
  funext x
  simp only [Function.comp_apply,update_apply,map_sum,map_mul,AlgHom.commutes]

theorem column_map (φ : R →ₐ[ℝ] S) (p : Pattern A → R) :
    φ ∘ column b D R p = column b D S (φ ∘ p) := by
  funext i
  simp only [Function.comp_apply,column_apply,map_sum,map_mul,AlgHom.commutes]

theorem column_pull (p : Pattern A → R) :
    column b (D.pull K) R p = column b D R (update K R p) := by
  funext i
  simp only [column_apply,Detector.pull,update_apply,map_sum,map_smul,Finsupp.finsetSum_apply,
    Finsupp.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

end

variable [MeasurableSpace A]

def frequency (q : Letters A) : Pattern A → ℝ := fun x => entries q x.1 x.2

theorem column_read (q : Letters A) :
    column b D ℝ (frequency q) = fun i => b.repr (D.read q) i := by
  funext i
  simp [column_apply,frequency,Detector.read,Detector.eval,Finsupp.finsetSum_apply]

variable [MeasurableSingletonClass A]

theorem update_frequency (q : Letters A) :
    update K ℝ (frequency q) = frequency (K.push q) := by
  funext x
  simp [update_apply,frequency,K.update]

theorem update_fixed {q : Letters A} (h : K.push q = q) :
    update K ℝ (frequency q) = frequency q := by rw [update_frequency,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter
end
