module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Packet

/-! Extract a subsequence of the actual magnetic laws from normalized
counterexamples to cancellation. The same subsequence carries the
thermal scaling and the signed zero pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror

open Critical Scalar Filter MeasureTheory NonGaussian Stress.Fixed
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {f : RealTest} {s : Set ℝ} {C U L α : ℝ} {k : ℕ}

theorem select (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hs : Unit.OnClusters ν S f s) (hb : Bound ν k C U L)
    (h : ¬ Eliminates ν α) :
    ∃ (n r : ℕ → ℕ) (X : ℕ → Observable) (Q : FieldLaw 2) (e : ℝ)
      (hp : ∀ i, 0 < n i),
      HasFieldLimit atTop
        (fun i => law ν S (probeUnit ν S f) (reciprocal (n i) (hp i))) Q ∧
      e ∈ s ∧ Unit.Scale ν n e ∧ Packet ν (e+α) n r X ∧
      (∀ i, meter ν (n i) (X i) = 0) ∧
      ∃ δ > (0:ℝ), ∀ i, δ ≤ prediction (X i) (n i) := by
  obtain ⟨δ,hδ,hbad⟩ := failure hν hb h
  choose r n X h using hbad
  have hp (i) : i+1 ≤ n i := (Nat.le_mul_of_pos_right _ (by
    have := (h i).start
    omega)).trans (h i).large
  obtain ⟨u,hu,hn⟩ := strictMono_subseq_of_id_le (u := n)
    (fun i => (Nat.le_succ _).trans (hp i))
  have hp' (i) : 0 < (n ∘ u) i := (Nat.succ_pos _).trans_le (hp _)
  obtain ⟨v,Q,hv,hQ,_⟩ := probe_extract hν hS hf (vanishing_reciprocal hn hp')
  obtain ⟨e,he,hscale⟩ := hs _ (fun i => hp' (v i)) Q (hn.comp hv) hQ
  have ht := thin (thin h hu) hv
  exact ⟨_,_,_,Q,e,fun i => hp' (v i),hQ,he,hscale,
    packet ht (hn.comp hv) hscale,fun i => (ht i).null,δ,hδ,fun i => (ht i).lower⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror
end
