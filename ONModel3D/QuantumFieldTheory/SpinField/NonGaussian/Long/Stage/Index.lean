module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Stage.Recurrence
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Interval

/-! Use the genuine prefix and the original terminal window at each interval. The lower and upper readings are consecutive masses of the initial experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
open Bridge Height.Crossing Threshold
open scoped Classical
namespace Stage

variable {Λ : Finset Site} {a b x : ↥Λ} {z : Stage Λ} {q : ↥Λ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {V c M ρ ε U : ℝ} {u j ℓ B : ℕ}
local notation "G" => freeGraph betaChi_pos.le Λ

variable {K δ η ξ A d C τ : ℝ} {k₀ k J N D L i : ℕ} {l : List Segment}

def atIndex (a : ↥Λ) (L N : ℕ) (K δ τ : ℝ) (k₀ k J : ℕ) (l : List Segment)
    (i : ℕ) (hi : i < l.length) : Stage Λ :=
  ⟨K,δ,k₀,k,J,l.take i,l[i],l.drop (i+1),1-τ/2,a,Crossing.ends Λ L (2^N)⟩

theorem at_schedule (a : ↥Λ) (L N : ℕ) (K δ τ : ℝ) (k₀ k J : ℕ) (l : List Segment)
    (i : ℕ) (hi : i < l.length) :
    (atIndex a L N K δ τ k₀ k J l i hi).schedule = l := by
  simp only [schedule,atIndex,← List.drop_eq_getElem_cons hi,List.take_append_drop]

theorem at_mass (a : ↥Λ) (L N : ℕ) (K δ τ : ℝ) (k₀ k J : ℕ) (l : List Segment)
    (i : ℕ) (hi : i < l.length) :
    let z := atIndex a L N K δ τ k₀ k J l i hi
    let H := retained law a L (2^N) (1-τ/2) K 3 δ k₀ k l
    z.incomingMass = H i ∧ z.outgoingMass = H (i+1) := by
  dsimp only [incomingMass,outgoingMass,screens]
  rw [at_schedule]
  simp only [retained,Crossing.volume,mass,atIndex,List.take_succ_eq_append_getElem hi]
  constructor <;> trivial

theorem at_valid {X : ℕ → ℝ} (hL : Admissible X η k₀ k J N l)
    (hK : 8 ≤ K) (hδ : 0 < δ) (hk₀ : 0 < k₀) (hk : 0 < k)
    (hs : δ + 1/(k₀:ℝ)^2 ≤ 1/1000000)
    (hi : i < l.length) (hl : l[i].long = true) (a : ↥Λ) (L : ℕ) (τ : ℝ) :
    (atIndex a L N K δ τ k₀ k J l i hi).Valid :=
  ⟨hK,hδ,hk₀,hk,hs,hl,X,η,N,by rwa [at_schedule]⟩

theorem ready (h : z.Valid) (hc : 0 < c) (hc' : c ≤ 1)
    (hd : 3100*(z.δ + 1/(z.k₀:ℝ)^2 * (3/4)^z.J) ≤ c/16)
    (hg : 120 ≤ c * (2:ℝ)^ℓ) (hf : 100*(z.K+6) ≤ (2:ℝ)^ℓ)
    (hu : u + z.k ≤ z.s.v) (hb : 16*(B:ℝ) ≤ c*2^u) (hl : 0 < ℓ) (x : ↥Λ) :
    (z.layer x).Ready c B u ℓ := by
  have hh : z.s.u + z.k = z.s.v := (h.layer x).length
  refine ⟨h.layer x,hc',hc,?_,hg,hf,show u ≤ z.s.u by omega,hb,hl⟩
  simpa only [Layer.drift,layer,error,h.kind,ite_true] using hd

def Closes (X : ℕ → ℝ) (A B ξ ε τ : ℝ) (k : ℕ) :=
  ∀ {v : ℕ} {m r : ℝ≥0∞} {P : ℕ → ℝ≥0∞}, k ≤ v →
    Recurrence X A B ξ ε v k 4 m P →
    r ≤ ENNReal.ofReal ((2:ℝ)^(-(1-τ/2)*k)) * m + P k →
    r ≤ ENNReal.ofReal ((2:ℝ)^(τ*k)*rootMass X v k) * m

theorem Setup.finish (h : z.Setup ν B u (delay ξ z.k) c V ρ M U ε d)
    (hν : IsFreeBoundaryState betaChi ν) (hg : Growth (dyadicLog (boxSum ν)) C)
    (hξ : 0 ≤ ξ) (hA : 0 ≤ A) (he : z.r = 1-τ/2)
    (hclose : Closes (boxSum ν) (envelope A d C) (factor z.K z.δ M ρ V U u) ξ ε τ z.k)
    (hcone : z.Survives ν V c A ξ (delay ξ z.k)) :
    z.outgoingMass ≤ ENNReal.ofReal (Long.cost ν τ z.k z.s) * z.incomingMass := by
  have hl := h.valid.layer z.start
  have hh := h.valid.outgoing
  rw [he] at hh
  rw [cost_eq _ _ (show z.s.u + z.k = z.s.v from hl.length)]
  exact hclose hl.le (h.recurrence hν hg hξ hA hcone) hh

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
