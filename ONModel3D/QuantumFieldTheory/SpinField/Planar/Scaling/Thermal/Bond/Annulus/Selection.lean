module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Annulus.Line
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! The Gram inequalities may hold on a further sequence. Once
the tests are fixed at a magnetic cluster, the actual oriented
projection has the same limit on every realizing sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {A : Annulus} {J : ℝ → ℝ} {u : ℕ → ℕ} {hup : ∀ i, 0 < u i}
    {x : ℕ → Vector ν} {y z : Magnetic Q}

theorem Strong.unique (h : Strong hS f hup x y) (h' : Strong hS f hup x z)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) : y = z := by
  have ht := (h.sub h').norm hc
  simp only [sub_self,norm_zero] at ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique ht tendsto_const_nhds))

theorem Strong.of_subsequence
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q))
    (hs : ∀ v : ℕ → ℕ, StrictMono v → ∃ w : ℕ → ℕ, StrictMono w ∧
      Strong hS f (u := u ∘ v ∘ w) (fun i => hup (v (w i))) (fun i => x (v (w i))) y) :
    Strong hS f hup x y := by
  intro ε hε
  obtain ⟨_,_,h⟩ := hs id strictMono_id
  obtain ⟨F,hF,_⟩ := h ε hε
  refine ⟨F,hF,?_⟩
  suffices ht : Tendsto (fun i => ‖x i - read ν hS f (reciprocal (u i) (hup i)) F‖)
      atTop (𝓝 ‖y - probe Q F‖) from ht.eventually_lt_const hF
  refine tendsto_of_subseq_tendsto fun k hk => ?_
  obtain ⟨v,hv,hkv⟩ := strictMono_subseq_of_tendsto_atTop hk
  obtain ⟨w,hw,hh⟩ := hs _ hkv
  exact ⟨v ∘ w,(hh.sub (strong_read hS f _ ν Q F)).norm
    (hc.comp (hkv.comp hw).tendsto_atTop)⟩

namespace Annulus

/-- Only the magnetic tests need to be common to the realizations
of one law. The further sequences can be chosen independently. -/
structure Selects (A : Annulus) (ν : State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (J : ℝ → ℝ) : Prop where
  profile : A.Profile Q J
  positive : ∀ hQ : Collision.HasProducts Q, A.Positive hQ
  further : ∀ (u : ℕ → ℕ) (hup : ∀ i, 0 < u i), StrictMono u →
    HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q →
    ∃ v : ℕ → ℕ, StrictMono v ∧
      A.Transfer ν hS f (u := u ∘ v) (fun i => hup (v i))

private theorem extract (hc : HasFieldLimit atTop
    (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q)
    {v : ℕ → ℕ} (hv : StrictMono v) :
    HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f) (reciprocal (u (v i)) (hup (v i)))) Q :=
  ⟨hc.1.comp hv.tendsto_atTop,fun n w => ⟨(hc.2 n w).1,fun _ => (hc.2 n w).2.1 _,
    (hc.2 n w).2.2.comp hv.tendsto_atTop⟩⟩

theorem Selects.directed (h : A.Selects ν hS f Q J) (hν : IsFreeBoundaryState betaChi ν)
    (hu : Tendsto u atTop atTop) (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q) :
    ∃ hl : A.Converges Q, Directed ν hS f hup (h.profile.line hl) := by
  have aux (k : ℕ → ℕ) (hk : StrictMono k) :
      ∃ w : ℕ → ℕ, StrictMono w ∧ A.Converges Q ∧ ∀ a : ℝ, 0 < a →
        Strong hS f (u := u ∘ k ∘ w) (fun i => hup (k (w i)))
          (fun i => near ν a (u (k (w i)))) (A.sphere Q a) := by
    obtain ⟨v,hv,hm⟩ := strictMono_subseq_of_tendsto_atTop (hu.comp hk.tendsto_atTop)
    have ht := extract hc (hk.comp hv)
    obtain ⟨w,hw,hg⟩ := h.further _ (fun i => hup (k (v i))) hm ht
    exact ⟨v ∘ w,hv.comp hw,hg.converges hν (hm.comp hw).tendsto_atTop
      (extract ht hw) h.profile (h.positive _)⟩
  obtain ⟨_,_,hl,_⟩ := aux id strictMono_id
  refine ⟨hl,fun a ha => Strong.of_subsequence hc.1 fun k hk => ?_⟩
  obtain ⟨w,hw,_,hh⟩ := aux k hk
  exact ⟨w,hw,hh a ha⟩

theorem Selects.dimension (h : A.Selects ν hS f Q J) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) :
    ∃ (hl : A.Converges Q) (e : ℝ), (h.profile.line hl).Dimension e := by
  obtain ⟨n,hn,ht,hl⟩ := Equator.Law.reciprocal_cluster hν hS hf hQ
  obtain ⟨k,hk,hm⟩ := strictMono_subseq_of_tendsto_atTop ht
  have hv := vanishing_reciprocal hm (fun i => hn (k i))
  have hc := Selection.probe_limit_of_tendsto hν hS hf hv (hl.comp hk.tendsto_atTop)
  obtain ⟨hp,hd⟩ := h.directed hν hm.tendsto_atTop hc
  exact ⟨hp,hd.realizes.dimension hν hc.1⟩

theorem Selects.unique (h : A.Selects ν hS f Q J) (hν : IsFreeBoundaryState betaChi ν)
    {A' : Annulus} {J' : ℝ → ℝ} (h' : A'.Selects ν hS f Q J')
    (hu : Tendsto u atTop atTop) (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q)
    {a : ℝ} (ha : 0 < a) : A.sphere Q a = A'.sphere Q a := by
  obtain ⟨_,hd⟩ := h.directed hν hu hc
  obtain ⟨_,hd'⟩ := h'.directed hν hu hc
  exact (hd a ha).unique (hd' a ha) hc.1

end Annulus
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
