module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Chain
public import UniqueCFT.Entropy.Contact.Interior
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Recover the resolvent of a moving window through countably many
fixed windows. The other algebra may also vary, including as the full
commutant of a disk. The proof does not need a finite entropy bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read

open Filter MeasureTheory Metric Set
open UniqueCFT.Entropy.Sweep (ProbeIndex probeBase exists_probe_exhaustion)
open UniqueCFT.Entropy.PulseWord.Algebra UniqueCFT.Entropy.Kosaki

variable {Z : Type*} [MeasurableSpace Z] {F G : Z → Set ℂ}

/-- Detection of an open region by fixed, relatively compact probes. -/
structure Detected (F : Z → Set ℂ) : Prop where
  opened : ∀ z, IsOpen (F z)
  bounded : ∀ z, Bornology.IsBounded (F z)
  valid : ∀ L : Set ℂ, MeasurableSet {z | closure L ⊆ F z}

theorem Detected.inter (h : Detected F) (g : Detected G) :
    Detected (fun z => F z ∩ G z) where
  opened z := (h.opened z).inter (g.opened z)
  bounded z := (h.bounded z).subset inter_subset_left
  valid L := by
    simp only [subset_inter_iff]
    exact (h.valid L).inter (g.valid L)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ξ : H} {M : Set ℂ → VonNeumannAlgebra H} {A B : Z → VonNeumannAlgebra H} {t : ℝ}

theorem Detected.measurable_resolvent (h : Detected F) (hξ : ‖ξ‖ = 1) (hM : Seamless M)
    (ht : 0 < t) (f : ProbeIndex → Z → ℝ) (hf : ∀ i, Measurable (f i))
    (he : ∀ i z, closure (probeBase i) ⊆ F z →
      f i z = resolvent ξ (A z) (M (probeBase i)) t) :
    Measurable fun z => resolvent ξ (A z) (M (F z)) t := by
  apply measurable_of_Ioi
  intro y
  suffices (fun z => resolvent ξ (A z) (M (F z)) t) ⁻¹' Ioi y =
      ⋃ i : ProbeIndex, {z | closure (probeBase i) ⊆ F z} ∩ f i ⁻¹' Ioi y by
    rw [this]
    exact MeasurableSet.iUnion fun i =>
      (h.valid _).inter (measurableSet_Ioi.preimage (hf i))
  ext z
  constructor
  · intro hy
    obtain ⟨p,hp⟩ := exists_probe_exhaustion (h.opened z)
    have hi := hp.inner hM.planar.isotone (hM.cover 1 one_pos) (h.opened z) (h.bounded z) ξ
    obtain ⟨n,hn⟩ := ((hi.resolvent_tendsto hξ (A z) ht).eventually_const_lt
      (show y < resolvent ξ (A z) (M (F z)) t from hy)).exists
    exact mem_iUnion.mpr ⟨p n,hp.inside n,by rw [mem_preimage,he _ _ (hp.inside n)]; exact hn⟩
  · intro hz
    obtain ⟨i,hi,hy⟩ := mem_iUnion.mp hz
    rw [mem_preimage,he _ _ hi] at hy
    exact lt_of_lt_of_le hy (resolvent_mono hξ le_rfl
      (hM.planar.isotone (subset_closure.trans hi)) ht)

theorem Detected.fixed (h : Detected F) (hξ : ‖ξ‖ = 1) (hM : Seamless M)
    (ht : 0 < t) (X : VonNeumannAlgebra H) :
    Measurable fun z => resolvent ξ X (M (F z)) t :=
  h.measurable_resolvent (A := fun _ => X) hξ hM ht (fun i _ => resolvent ξ X (M (probeBase i)) t)
    (fun _ => measurable_const) (fun _ _ _ => rfl)

theorem measurable_mutual (hξ : ‖ξ‖ = 1)
    (h : ∀ t : ℝ, 0 < t → Measurable fun z => resolvent ξ (A z) (B z) t) :
    Measurable fun z => mutualInfo ξ (A z) (B z) := by
  let u (t : Ioi (0:ℝ)) (z : Z) := integrand (resolvent ξ (A z) (B z)) t
  have hu : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun z => (integrand_continuous hξ (A z) (B z)).domRestrict)
      (fun t => (h t t.2).sub measurable_const)
  let p (t : ℝ) : Ioi (0:ℝ) :=
    ⟨if 0 < t then t else 1, by change 0 < _; split <;> first | assumption | exact one_pos⟩
  have hp : Measurable p :=
    (show Measurable (fun t : ℝ => if 0 < t then t else 1) from
      Measurable.ite measurableSet_Ioi measurable_id measurable_const).subtype_mk
  have hv : Measurable (Function.uncurry (fun t z => u (p t) z)) :=
    hu.comp ((hp.comp measurable_fst).prodMk measurable_snd)
  have he (z : Z) : mutualInfo ξ (A z) (B z) = ∫ t in Ioi (0:ℝ), u (p t) z := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [u,p,ite_eq_left (show 0 < t from ht)]
  simp only [he]
  exact hv.stronglyMeasurable.integral_prod_left.measurable

theorem Detected.mutual (h : Detected F) (g : Detected G)
    (hξ : ‖ξ‖ = 1) (hM : Seamless M) (hd : ∀ z, Disjoint (F z) (G z)) :
    Measurable fun z => mutualInfo ξ (M (F z)) (M (G z)) := by
  refine measurable_mutual hξ fun t ht =>
    g.measurable_resolvent (A := fun z => M (F z)) hξ hM ht
      (fun i z => resolvent ξ (M (probeBase i)) (M (F z)) t)
      (fun _ => h.fixed hξ hM ht _) fun i z hi => ?_
  exact resolvent_swap hξ
    (hM.planar.locality ((hd z).symm.mono (subset_closure.trans hi) Subset.rfl)) ht

theorem Detected.exterior (h : Detected F) (hξ : ‖ξ‖ = 1) (hM : Seamless M)
    {r : Z → ℝ} (hr : Measurable r) :
    Measurable fun z => mutualInfo ξ (M (ball 0 (r z))).commutant (M (F z)) := by
  refine measurable_mutual hξ fun t ht =>
    h.measurable_resolvent (A := fun z => (M (ball 0 (r z))).commutant) hξ hM ht
      (fun i z => resolvent ξ (M (ball 0 (r z))).commutant (M (probeBase i)) t)
      (fun i => ?_) (fun _ _ _ => rfl)
  have ha : Antitone fun s : ℝ => resolvent ξ (M (ball 0 s)).commutant (M (probeBase i)) t :=
    fun _ _ hs => resolvent_mono hξ (anti (hM.planar.isotone (ball_subset_ball hs))) le_rfl ht
  exact ha.measurable.comp hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read
end
