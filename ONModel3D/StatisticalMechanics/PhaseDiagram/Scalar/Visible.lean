module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Mark

/-! Finite observations of the support with one edge removed,
scalar-phase §3.3 and §5.1. The same set of bonds witnesses both
reachability and the first exit from the box. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter

def Local (S : Finset LatticeBond) (U : Set Net) : Prop :=
  ∀ ω τ : Net, (∀ d ∈ S, (d ∈ support ω ↔ d ∈ support τ)) → (ω ∈ U ↔ τ ∈ U)

def broken (e : LatticeBond) (ω : Net) : SimpleGraph Site :=
  (network ω).deleteEdges {s(e.1, target e)}

theorem broken_eq (e : LatticeBond) (ω : Net) :
    broken e ω = graph (support ω \ {e}) :=
  graph_delete (support ω) e

def see (e : LatticeBond) (x y : Site) (n : ℕ) : Set Net :=
  {ω | (graph (support ω ∩ ↑((bonds n).erase e))).Reachable x y}

theorem mem_see (e : LatticeBond) (x y : Site) (n : ℕ) (ω : Net) :
    ω ∈ see e x y n ↔ (graph (support ω ∩ ↑((bonds n).erase e))).Reachable x y := Iff.rfl

theorem local_see (e : LatticeBond) (x y : Site) (n : ℕ) :
    Local ((bonds n).erase e) (see e x y n) := by
  intro ω τ h
  have he : support ω ∩ ↑((bonds n).erase e) = support τ ∩ ↑((bonds n).erase e) := by
    ext d
    exact and_congr_left fun hd => h d hd
  rw [mem_see, mem_see, he]

theorem see_mono (e : LatticeBond) (x y : Site) : Monotone (see e x y) := by
  intro n m h ω hw
  have hb : bonds n ⊆ bonds m := incident_mono ((monotone_nat_of_le_succ Pressure.box_succ) h)
  rw [mem_see] at hw ⊢
  refine hw.mono (graph_mono ?_)
  exact fun _ hd => ⟨hd.1, Finset.erase_subset_erase e hb hd.2⟩

theorem see_reachable {e : LatticeBond} {x y : Site} {n : ℕ} {ω : Net}
    (h : ω ∈ see e x y n) : (broken e ω).Reachable x y := by
  rw [broken_eq]
  rw [mem_see] at h
  refine h.mono (graph_mono ?_)
  exact fun _ hd => ⟨hd.1, Finset.ne_of_mem_erase hd.2⟩

private theorem see_step {e : LatticeBond} {x y : Site} {n : ℕ} {ω : Net}
    (h : (broken e ω).Adj x y) (hx : x ∈ box n) :
    (graph (support ω ∩ ↑((bonds n).erase e))).Adj x y := by
  rw [broken_eq, graph_adj] at h
  obtain ⟨f, hf, he⟩ := h
  refine graph_adj.mpr ⟨f, ⟨hf.1, Finset.mem_erase.mpr ⟨hf.2, mem_incident.mpr ?_⟩⟩, he⟩
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hx
  · exact Or.inr hx

theorem eventually_see {e : LatticeBond} {x y : Site} {ω : Net}
    (h : (broken e ω).Reachable x y) : ∀ᶠ n in atTop, ω ∈ see e x y n := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Eventually.of_forall fun _ => SimpleGraph.Reachable.rfl
  | @tail u v _ huv ih =>
    filter_upwards [ih, eventually_subset_box {u}] with n hn hu
    exact ((mem_see e x u n ω).mp hn).trans (see_step huv (hu (by simp))).reachable

theorem iUnion_see (e : LatticeBond) (x y : Site) :
    (⋃ n, see e x y n) = {ω | (broken e ω).Reachable x y} := by
  ext ω
  rw [Set.mem_iUnion]
  exact ⟨fun ⟨_, h⟩ => see_reachable h, fun h => (eventually_see h).exists⟩

/-- The first step leaving the box still uses a bond incident to the box. -/
theorem see_exit (e : LatticeBond) (x : Site) (n : ℕ) (ω : Net) :
    (∃ y ∉ box n, ω ∈ see e x y n) ↔ (∃ y ∉ box n, (broken e ω).Reachable x y) := by
  refine ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, see_reachable h⟩, ?_⟩
  rintro ⟨y, hy, h⟩
  suffices h' : ω ∈ see e x y n ∨ ∃ z ∉ box n, ω ∈ see e x z n from
    h'.elim (fun p => ⟨y, hy, p⟩) id
  clear hy
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl SimpleGraph.Reachable.rfl
  | @tail u v _ huv ih =>
    rcases ih with hu | hh
    · by_cases hx : u ∈ box n
      · exact Or.inl (((mem_see e x u n ω).mp hu).trans (see_step huv hx).reachable)
      · exact Or.inr ⟨u, hx, hu⟩
    · exact Or.inr hh

def look (e : LatticeBond) (n : ℕ) : Set Net :=
  {ω | (∃ y ∉ box n, ω ∈ see e e.1 y n) ∧ (∃ y ∉ box n, ω ∈ see e (target e) y n) ∧
    ω ∉ see e e.1 (target e) n}

theorem mem_look (e : LatticeBond) (n : ℕ) (ω : Net) :
    ω ∈ look e n ↔
      (∃ y ∉ box n, (broken e ω).Reachable e.1 y) ∧
      (∃ y ∉ box n, (broken e ω).Reachable (target e) y) ∧ ω ∉ see e e.1 (target e) n :=
  and_congr (see_exit e e.1 n ω) (and_congr (see_exit e (target e) n ω) Iff.rfl)

theorem local_look (e : LatticeBond) (n : ℕ) : Local ((bonds n).erase e) (look e n) := by
  intro ω τ h
  simp only [look, Set.mem_ofPred_eq, fun x y => local_see e x y n ω τ h]

theorem look_antitone (e : LatticeBond) : Antitone (look e) := by
  intro n m h ω hw
  have hb : box n ⊆ box m := (monotone_nat_of_le_succ Pressure.box_succ) h
  obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩, hn⟩ := (mem_look e m ω).mp hw
  exact (mem_look e n ω).mpr ⟨⟨x, fun p => hx (hb p), hx'⟩,
    ⟨y, fun p => hy (hb p), hy'⟩, fun p => hn (see_mono e _ _ h p)⟩

theorem infiniteAt_iff_exit (G : SimpleGraph Site) (x : Site) :
    InfiniteAt G x ↔ ∀ n, ∃ y ∉ box n, G.Reachable x y := by
  constructor
  · intro h n
    obtain ⟨y, hy, hn⟩ := Set.Infinite.exists_notMem_finset h (box n)
    exact ⟨y, hn, hy⟩
  · intro h hf
    obtain ⟨n, hn⟩ := (eventually_subset_box hf.toFinset).exists
    obtain ⟨y, hy, hr⟩ := h n
    exact hy (hn (hf.mem_toFinset.mpr hr))

theorem mem_iInter_look (e : LatticeBond) (ω : Net) :
    ω ∈ ⋂ n, look e n ↔ InfiniteAt (broken e ω) e.1 ∧ InfiniteAt (broken e ω) (target e) ∧
      ¬ (broken e ω).Reachable e.1 (target e) := by
  rw [Set.mem_iInter, infiniteAt_iff_exit, infiniteAt_iff_exit]
  constructor
  · intro h
    refine ⟨fun n => ((mem_look e n ω).mp (h n)).1, fun n =>
      ((mem_look e n ω).mp (h n)).2.1, fun hr => ?_⟩
    obtain ⟨n, hn⟩ := (eventually_see hr).exists
    exact ((mem_look e n ω).mp (h n)).2.2 hn
  · rintro ⟨hx, hy, hn⟩ n
    exact (mem_look e n ω).mpr ⟨hx n, hy n, fun p => hn (see_reachable p)⟩

theorem visible (e : LatticeBond) (x y : Site) (n : ℕ) :
    ∃ S : Finset LatticeBond, e ∉ S ∧ Local S (look e n) ∧ Local S (see e x y n) ∧
      ∀ ω ∈ see e x y n, (graph (support ω ∩ ↑S)).Reachable x y :=
  ⟨(bonds n).erase e, Finset.notMem_erase _ _, local_look e n, local_see e x y n,
    fun _ h => h⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
