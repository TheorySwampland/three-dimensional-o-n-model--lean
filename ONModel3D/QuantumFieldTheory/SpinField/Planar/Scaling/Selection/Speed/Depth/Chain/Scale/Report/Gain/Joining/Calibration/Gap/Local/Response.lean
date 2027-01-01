module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Physical

/-! The menu may use actual graphs near the reference graphs. Keep the
letter weights fixed and normalize once more on the varying columns.
The constants hold simultaneously for all sufficiently large scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local

open Filter Critical Network Network.Flow Finset
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Acceleration.Menu
open scoped Topology Classical

variable {κ A : Type} [Fintype κ] [Fintype A] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} (X : High.Supply κ Q Δ p d u η) (s : Signal A X.F u Δ σ)
    {ι : Type} {l : Filter ι} {M b k : ι → ℕ} {r : ℝ} {j n : ℕ}
local notation "E" => Mass X.F u

def Responds (r : ℝ) (m j n b k : ℕ) (v : Fin 2 → E) (C D : ℝ) : Prop :=
  ∃ Y : Menu A m (m-m/2) X.m.Q, ‖Y.J‖ ≤ C ∧ (∀ w, ‖Y.probe w‖ ≤ D) ∧
    ∀ (f : Word A m → ℝ) (O : E →L[ℝ] ℝ),
    (∀ a, ∑ w, f w * s.weight r m j n b k (X.F.ends.inner a) w =
      O (wordGraph X.h (X.F.ends.inner a) r m j n v)) →
    ∀ x, ∑ w, f w * Y.probe w x = O (Y.J x)

theorem responses (hs : Size X.F r j n) (hl : s.Leg X.h X.c)
    (hm : Tendsto (fun i => (width (M i):ℝ)) l atTop)
    (hb : Tendsto b l atTop) (hk : Tendsto k l atTop) :
    ∃ C ≥ (1:ℝ), ∀ᶠ i in l, ∀ᶠ v in 𝓝 (s.vector j n (b i) (k i)),
      ∀ D : ℝ, (∀ w, ‖(s.reading X.h r (M i) j n (b i) (k i)).probe w‖ ≤ D) →
      Responds X s r (M i) j n (b i) (k i) v C (D*C) := by
  let P := ι × (Fin 2 → E)
  let g : Filter P := l.curry (𝓝 0)
  have h₁ : Tendsto Prod.fst g l := tendsto_fst.mono_left curry_le_prod
  have h₂ : Tendsto Prod.snd g (𝓝 0) := tendsto_snd.mono_left curry_le_prod
  let v := fun q : P => s.vector j n (b q.1) (k q.1) + q.2
  have hv : ∀ c, Tendsto (fun q => v q c) g (𝓝 (pure X.h X.c j n Δ c)) := by
    intro c
    have ht := ((s.vector_limit X.h X.c hb hk hl j n c).comp h₁).add
      (tendsto_pi_nhds.mp h₂ c)
    simpa only [Function.comp_apply,Pi.zero_apply,add_zero,v,Pi.add_apply] using ht
  let Y (q : P) := {s.reading X.h r (M q.1) j n (b q.1) (k q.1) with
    graph := graph X.h r (M q.1) j n (v q)}
  have he (x : κ → ℝ) : Tendsto (fun i => X.m.Q ((Y i).graph x)) g (𝓝 (target X j x)) := by
    have ht := (X.m.Q.continuous.tendsto _).comp (graph_limit X.h (M ∘ Prod.fst) r j n hv x)
    have hu := ht.add ((pure_limit X hs hm x).comp h₁)
    simp only [Function.comp_apply,map_zero,map_sub,sub_add_cancel,zero_add] at hu
    exact hu
  obtain ⟨B,hB,hg⟩ := graph_bounded X.h (M ∘ Prod.fst) r j n hv
  obtain ⟨C,hC,hc⟩ := normalize (Q := X.m.Q) Y (onto X j) he hB hg
  refine ⟨max 1 (max C (B*C)),le_max_left _ _,?_⟩
  filter_upwards [eventually_curry_iff.mp hc] with i hi
  let z := s.vector j n (b i) (k i)
  have ht : Tendsto (fun w => w - z) (𝓝 z) (𝓝 0) := by
    simpa only [sub_self,id_eq] using (tendsto_id (x := 𝓝 z)).sub (tendsto_const_nhds (x := z))
  filter_upwards [ht.eventually hi] with w hw D hd
  let y := Y (i,w-z)
  obtain ⟨T,h,ht',hJ⟩ := hw
  refine ⟨y.normalized T h,hJ.trans ((le_max_right _ _).trans (le_max_right _ _)),fun a => ?_,fun f O hf =>
    y.exact T h f O ?_⟩
  · have hb' : ‖y.probe a‖ ≤ D := hd a
    exact ((y.probe a).opNorm_comp_le T).trans (mul_le_mul hb'
      (ht'.trans ((le_max_left _ _).trans (le_max_right _ _))) (norm_nonneg T)
      ((norm_nonneg _).trans hb'))
  have hw' : v (i,w-z) = w := by change z + (w-z) = w; abel
  have hy : y.graph = graph X.h r (M i) j n w := by unfold y Y; dsimp only; rw [hw']
  rw [hy]
  exact fold_exact X.F O f _ (fun w a => s.weight r (M i) j n (b i) (k i)
    (X.F.ends.inner a) w) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local
end
