module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Frequent

/-! A finite set of coefficient tables can be required along the same diagonal as any family of measurements. The construction works both in the original filter and along a frequently failing subsequence of filters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

open Filter Meet Network Resolve
open Selection.Path Selection.Path.Series
open scoped Classical Topology

variable {P Z X D E : Type}
    [MeasurableSpace P] [Fintype P] [DiscreteMeasurableSpace P]
    [MeasurableSpace Z] [Fintype Z] [DiscreteMeasurableSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ} {b m : ℕ → ℕ} {k n : ℕ} {γ η : ℝ}
    {T : Line.Trace X P} {W : Line.Trace X Z}
    {H : E →L[ℝ] E}
    {L : Table.Map P →L[ℝ] E →L[ℝ] E} {M : Table.Map Z →L[ℝ] E →L[ℝ] E}
    {c d : ℕ → ℝ} {J : Family ℕ X (Both (D →L[ℝ] E))}
    {u : ℕ → Signal X D E}

local notation "Hist" => Both (D →L[ℝ] E)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 1536
variable {r : Weights k γ η} {g : Filter ℕ}
    {K : ℕ → Table.Map (P × ℕ)} {Q : ℕ → Table.Map (Z × ℕ)}
    {a : Table.Map (P × ℕ)} {e : Table.Map (Z × ℕ)}
    {R : Ledger l w T K r} {S : Ledger l w W Q r}
    {p : ∀ n, Probe X D n}

theorem choose_late {A : Type} [Nonempty A] {p : ℕ → A → Prop}
    (h : ∀ᶠ s in l, ∃ y, p s y) : ∃ a : ℕ → A, ∀ᶠ s in l, p s (a s) := by
  refine ⟨fun s => if h : ∃ y, p s y then h.choose else Classical.arbitrary A, ?_⟩
  filter_upwards [h] with s hs
  rw [dite_eq_left hs]
  exact hs.choose_spec

theorem finite_record (R : Ledger l w T K r) (B n : ℕ) :
    ∀ᶠ s in l, ∀ i ≤ n, (R i).At s B n := by
  filter_upwards [(eventually_all_finset (Finset.range (n+1))).mpr
    (fun i _ => (R i).late B n)] with s hs i hi
  exact hs i (Finset.mem_range_succ_iff.mpr hi)

omit [Fintype P] in
theorem track_late (hg : g ≤ l) (hm : Tendsto m g atTop)
    (h : ∀ᶠ s in g, ∀ i ≤ m s, (R i).At s (b s) (m s)) :
    Tracked (finer hg R) b m := by
  intro i
  refine (finer hg R i).exact_of_late hm (Eventually.of_forall fun _ => le_rfl) ?_
  filter_upwards [hm.eventually_ge_atTop i,h] with s hs he
  exact he i hs

theorem schedule (hl : l ≤ atTop) (R : Ledger l w T K r) (S : Ledger l w W Q r)
    {p : ℕ → ℕ → ℕ → Prop}
    (h : ∀ n, ∀ᶠ B in atTop, ∀ᶠ s in l, p n B s) :
    ∃ b m : ℕ → ℕ, Tendsto b l atTop ∧ Tendsto m l atTop ∧
      Tracked R b m ∧ Tracked S b m ∧ ∀ᶠ s in l, p (m s) (b s) s := by
  choose B hb he using fun n => ((eventually_ge_atTop n).and (h n)).exists
  obtain ⟨m,hm,hp⟩ := diagonal hl fun n =>
    (he n).and ((finite_record R (B n) n).and (finite_record S (B n) n))
  have hu : Tendsto (B ∘ m) l atTop := tendsto_atTop_mono (fun s => hb (m s)) hm
  have hr := track_late (b := B ∘ m) (R := R) le_rfl hm (hp.mono fun _ hs => hs.2.1)
  have hs := track_late (b := B ∘ m) (R := S) le_rfl hm (hp.mono fun _ hs => hs.2.2)
  exact ⟨B ∘ m,m,hu,hm,fun i => hr i,fun i => hs i,hp.mono fun _ h => h.1⟩

theorem schedule_frequently (hl : l ≤ atTop) (R : Ledger l w T K r) (S : Ledger l w W Q r)
    {p : ℕ → ℕ → ℕ → Prop}
    (h : ∀ n, ∃ᶠ B in atTop, ∃ᶠ s in l, p n B s) :
    ∃ g : Filter ℕ, ∃ hg : g ≤ l, g.NeBot ∧
      ∃ b m : ℕ → ℕ, Tendsto b g atTop ∧ Tendsto m g atTop ∧
        Tracked (finer hg R) b m ∧ Tracked (finer hg S) b m ∧
          ∀ᶠ s in g, p (m s) (b s) s := by
  choose B he hb using fun n => ((h n).and_eventually (eventually_ge_atTop n)).exists
  obtain ⟨g,hg,hh,m,hm,hp⟩ := frequent_diagonal hl fun n =>
    (he n).and_eventually ((finite_record R (B n) n).and (finite_record S (B n) n))
  have hu : Tendsto (B ∘ m) g atTop := tendsto_atTop_mono (fun s => hb (m s)) hm
  have hr := track_late (b := B ∘ m) (R := R) hg hm (hp.mono fun _ hs => hs.2.1)
  have hs := track_late (b := B ∘ m) (R := S) hg hm (hp.mono fun _ hs => hs.2.2)
  exact ⟨g,hg,hh,B ∘ m,m,hu,hm,hr,hs,hp.mono fun _ h => h.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
