module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Diagonal
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic.Choose

/-! A ratio working eventually for every convergent scalar perturbation
can be chosen before the perturbation. Select one bad perturbation per
visit and arrange to test every offending ratio infinitely often. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short

open Filter
open scoped Topology

variable {T : Type*} [TopologicalSpace T] {c : T}
    {l : Filter ℕ} [l.IsCountablyGenerated]

theorem extend {k : ℕ → ℕ} {z : ℕ → T} (hk : StrictMono k) (hz : Tendsto z atTop (𝓝 c)) :
    Tendsto (Function.extend k z (fun _ => c)) atTop (𝓝 c) := by
  intro U hU
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hz.eventually hU)
  change ∀ᶠ i in atTop, Function.extend k z (fun _ => c) i ∈ U
  filter_upwards [eventually_ge_atTop (k N)] with i hi
  by_cases h : ∃ j, k j = i
  · obtain ⟨j,rfl⟩ := h
    rw [hk.injective.extend_apply]
    exact hN j (hk.le_iff_le.mp hi)
  rw [Function.extend_apply' _ _ _ h]
  exact mem_of_mem_nhds hU

theorem selection (hl : l ≤ atTop) [IsCountablyGenerated (𝓝 c)]
    {P : ℕ → ℕ → T → Prop}
    (h : ∀ n, ∃ᶠ x in l ×ˢ 𝓝 c, P n x.1 x.2) :
    ∃ z : ℕ → T, Tendsto z atTop (𝓝 c) ∧ ∀ n, ∃ᶠ i in l, P n i (z i) := by
  obtain ⟨B,hB⟩ := (l ×ˢ 𝓝 c).exists_antitone_basis
  have he (s j : ℕ) : ∃ x ∈ B s, P s.unpair.1 x.1 x.2 ∧ j < x.1 := by
    have ht : ∀ᶠ x in l ×ˢ 𝓝 c, j < x.1 :=
      tendsto_fst.eventually ((eventually_gt_atTop j).filter_mono hl)
    have hbs : ∀ᶠ x in l ×ˢ 𝓝 c, x ∈ B s := hB.mem s
    obtain ⟨x,hp,hb,hj⟩ := ((h s.unpair.1).and_eventually (hbs.and ht)).exists
    exact ⟨x,hb,hp,hj⟩
  choose f hf hP hlt using he
  let g := fun n => Nat.rec (motive := fun _ => ℕ × T) (f 0 0)
    (fun i x => f (i+1) x.1) n
  have hg (n) : g n ∈ B n ∧ P n.unpair.1 (g n).1 (g n).2 := by
    cases n with
    | zero => exact ⟨hf 0 0,hP 0 0⟩
    | succ n => exact ⟨hf _ (g n).1,hP _ (g n).1⟩
  have htg : Tendsto g atTop (l ×ˢ 𝓝 c) := by
    intro U hU
    obtain ⟨N,hN⟩ := hB.mem_iff.mp hU
    change ∀ᶠ i in atTop, g i ∈ U
    filter_upwards [eventually_ge_atTop N] with j hj
    exact hN (hB.antitone hj (hg j).1)
  have hk : StrictMono (fun i => (g i).1) := strictMono_nat_of_lt_succ fun n =>
    hlt (n+1) (g n).1
  let z := Function.extend (fun i => (g i).1) (fun i => (g i).2) (fun _ => c)
  refine ⟨z,extend hk (tendsto_snd.comp htg),fun n => ?_⟩
  have ht : Tendsto (Nat.pair n) atTop atTop :=
    tendsto_atTop_mono (Nat.right_le_pair n) tendsto_id
  refine ((tendsto_fst.comp htg).comp ht).frequently (Frequently.of_forall fun i => ?_)
  have hp := (hg (Nat.pair n i)).2
  rw [Nat.unpair_pair] at hp
  simp only [Function.comp_apply,z,hk.injective.extend_apply]
  exact hp

theorem uniform (hl : l ≤ atTop) [IsCountablyGenerated (𝓝 c)] {Y : Type*}
    {P : ℕ → Y → ℕ → T → Prop}
    (h : ∀ z : ℕ → T, Tendsto z atTop (𝓝 c) →
      ∀ᶠ n in atTop, ∀ y, ∀ᶠ i in l, P n y i (z i)) :
    ∀ᶠ n in atTop, ∀ y, ∀ᶠ x in l ×ˢ 𝓝 c, P n y x.1 x.2 := by
  by_contra hn
  obtain ⟨t,ht,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  push Not at hbad
  choose y hy using hbad
  obtain ⟨z,hz,he⟩ := selection hl
    (P := fun n i x => ¬ P (t n) (y n) i x) hy
  obtain ⟨n,hh⟩ := (ht.eventually (h z hz)).exists
  exact (he n) ((hh (y n)).mono fun _ hp => not_not.mpr hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short
end
