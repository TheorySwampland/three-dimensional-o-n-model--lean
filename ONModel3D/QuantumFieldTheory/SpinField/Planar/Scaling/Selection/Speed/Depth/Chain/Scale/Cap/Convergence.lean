module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Convergence.Probe
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! The cost that vanishes on all late times can be chosen
independently of the summable allowance in the local drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap

open Asymptotics Critical Filter MeasureTheory NonGaussian UniqueCFT.Rigidity
open scoped Topology

private theorem summable_allowance {u : ℕ → ℝ} {δ : ℝ}
    (hu : ∀ n, 0 < u n) (ht : Tendsto u atTop (𝓝 0))
    (hs : Summable (fun n => u n ^ 2)) (hδ : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ (∀ n, ε n ≤ 1) ∧
      Summable (fun n => ε n ^ δ) ∧ ∀ᶠ n in atTop, ε n = u n ^ k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/δ)
  have hk₀ : 0 < k := Nat.cast_pos.mp ((div_pos two_pos hδ).trans hk)
  have hkδ : 2 ≤ (k:ℝ) * δ := ((div_lt_iff₀ hδ).mp hk).le
  let ε (n : ℕ) : ℝ := if u n ≤ 1 then u n ^ k else 0
  have hε (n : ℕ) : 0 ≤ ε n := by
    unfold ε
    split
    · exact pow_nonneg (hu n).le _
    · exact le_rfl
  have hε' (n : ℕ) : ε n ≤ 1 := by
    unfold ε
    split_ifs with h
    · exact pow_le_one₀ (hu n).le h
    · exact zero_le_one
  refine ⟨k,hk₀,ε,hε,hε',Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (hε n) _) ?_ hs,?_⟩
  · intro n
    unfold ε
    split_ifs with h
    · rw [← Real.rpow_natCast_mul (hu n).le,← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge (hu n) h hkδ
    · rw [Real.zero_rpow hδ.ne']
      positivity
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  simp [ε,hn.le]

variable {X E B : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {Y : ℕ → X} {Q : X} {u : ℕ → ℝ}
    {G : B → B →L[ℝ] B →L[ℝ] ℝ} {f : B → B}

theorem analytic (hu : ∀ n, 0 < u n) (ht : Tendsto u atTop (𝓝 0))
    (hs : Summable (fun n => u n ^ 2)) (h : Relative G f) (hf : AnalyticAt ℝ f 0)
    (hstart : ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧ Tendsto (Y ∘ a) atTop (𝓝 Q))
    (hchart : ∀ k : ℕ, 0 < k →
      let l := atTop ⊓ comap Y (𝓝 Q)
      ∃ (Z : ℕ → E) (z : E) (w : ℕ → ℝ) (x : ℕ → B), (∀ n, 0 ≤ w n) ∧
        Tendsto Z l (𝓝 z) ∧
        (∀ b : ℕ → ℕ, Tendsto b atTop atTop →
          Tendsto (Z ∘ b) atTop (𝓝 z) → Tendsto (Y ∘ b) atTop (𝓝 Q)) ∧
        (∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧ w =O[l] r) ∧
        (fun n => Z (n+1) - Z n) =O[l] w ∧
        ∃ c > (0 : ℝ), ∃ b ≥ (0 : ℝ), Drift l x w (fun n => u n ^ k) f c b) :
    Tendsto Y atTop (𝓝 Q) := by
  obtain ⟨U,a,L,D,δ,ha,hL,hD,hδ,hδ',hz,hg⟩ := potential_of_analytic h hf
  obtain ⟨k,hk,ε,hε,hε',hsum,he⟩ := summable_allowance hu ht hs hδ
  obtain ⟨Z,z,w,x,hw,hread,hident,⟨r,hr,hrt,hupper⟩,hjump,c,hc,b,hb,hd⟩ := hchart k hk
  have hd' := h.regular.hasStrictFDerivAt h.flat one_ne_zero
  obtain ⟨d,hd₀,A,hA,he'⟩ := gain_of_potential hd' ha hL hD hδ hz hg hc hb
  obtain ⟨H,c',C,hc',hC,hstep⟩ := exists_control
    (U := U ∘ x) hd₀ hA hδ hδ' hw hε hε'
  refine Radial.Convergence.exit (H := H) hr hrt hw hε hc' hC hδ hsum
    hstart hread hident hupper hjump ?_
  filter_upwards [he' hd,he.filter_mono inf_le_left] with n hn hεn
  apply hstep
  unfold Gain
  rw [hεn]
  exact hn

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2} {H : ℝ → ℝ} {s₀ ℓ β : ℝ} {Z : ℕ → E} {z : E}

theorem probe
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hP : P ∈ clusterLaws ν S p) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (h : Relative G f) (hf : AnalyticAt ℝ f 0)
    (hread : Tendsto Z (visit ν S p P s₀ ℓ) (𝓝 z))
    (hident : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → Tendsto (Z ∘ a) atTop (𝓝 z) →
      Tendsto (fun j => law ν S (probeUnit ν S p) (mesh s₀ ℓ (a j))) atTop (𝓝 P))
    (hchart : ∀ k : ℕ, 0 < k →
      let l := visit ν S p P s₀ ℓ
      let u := cost H β s₀ ℓ
      ∃ (w : ℕ → ℝ) (x : ℕ → B), (∀ n, 0 ≤ w n) ∧
        (∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧ w =O[l] r) ∧
        (fun n => Z (n+1) - Z n) =O[l] w ∧
        ∃ c > (0 : ℝ), ∃ b ≥ (0 : ℝ), Drift l x w (fun n => u n ^ k) f c b) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) P ∧ clusterLaws ν S p = {P} := by
  have := recurrent hν hS hp hP hℓ hβ hH hv s₀
  have := probe_visit_countablyGenerated hν hS hp (vanishing_mesh s₀ hℓ) P
  obtain ⟨a,ha,_⟩ := exists_seq_forall_of_frequently
    (Eventually.frequently (Eventually.of_forall (f := visit ν S p P s₀ ℓ) fun _ => trivial))
  obtain ⟨ha',haY⟩ := tendsto_inf.mp ha
  have hu (n : ℕ) : 0 < cost H β s₀ ℓ n :=
    add_pos_of_nonneg_of_pos (hH.nonneg _) (error_pos _ _)
  apply Radial.Convergence.full hν hS hp hP hℓ hβ hH hv (s₀ := s₀)
  refine analytic (E := E) hu (hH.tendsto_cost _ hℓ hβ) (hH.summable_cost_sq _ hℓ hβ)
    h hf ⟨a,ha',tendsto_comap_iff.mp haY⟩ ?_
  intro k hk
  obtain ⟨w,x,hw,hupper,hjump,hdrift⟩ := hchart k hk
  exact ⟨Z,z,w,x,hw,hread,hident,hupper,hjump,hdrift⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap
end
